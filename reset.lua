#!/usr/bin/env lua
local script_path = arg[0] or debug.getinfo(1, "S").source:match("^@(.+)$") or "."
local conf_dir = script_path:match("^(.+)[/\\]") or "."
dofile(conf_dir .. "/conf.lua")

local function usage()
    print([[
Rewrites every buildable case's IR baseline in ]] .. LOCK_DIR .. [[/.

The authoring overwrite for run.lua's drift observatory: baselines are
rewritten from THIS build and drift detection restarts here. Relock on
wanted drift only — a deliberate change, fix or improvement — or to give
new cases their first baseline. A green run.lua right afterwards is a
self-check, not a receipt: the baselines came from the same build.

The relock receipt (ground rule 5: record what moved): the previous
store is diffed before the overwrite, every lock lands in exactly one
bucket — moved, added, removed, identical — and the per-lock diffs plus
the complete manifest land in target/relock/, which run.lua never
wipes. The .origin stamp carries -dirty when the tree it minted from
was unclean.

Usage: lua reset.lua]])
end

local ARGS = { ... }
if ARGS[1] and ARGS[1] ~= "run" then
    usage()
    io.stderr:write("\nunknown argument: " .. ARGS[1] .. "\n")
    os.exit(1)
end

do
    -- --workspace is the law, not decoration: the root package is
    -- lib-only and the `alm` binary lives in crates/alm-driver, so a
    -- plain `cargo build --release` silently builds no binary and every
    -- mint below dies with "No such file or directory".
    local ok = exec_cmd("cargo build --release --workspace --quiet > /dev/null 2> " .. BERR)
    if not ok then
        print("\27[31mcargo build failed — refusing to lock:\27[0m\n" .. read_file(BERR))
        os.exit(1)
    end
end

local corpus = scan_corpus()
if #corpus.bad > 0 then
    for _, b in ipairs(corpus.bad) do
        print(string.format("\27[31m✗\27[0m %s — classification conflict, nothing locked: %s", b[1], b[2]))
    end
    os.exit(1)
end

local lockables = {}
for _, n in ipairs(corpus.positive) do table.insert(lockables, n) end
for _, n in ipairs(corpus.panic) do table.insert(lockables, n) end

-- Stage locks in a temporary directory so a single compile failure never leaves
-- LOCK_DIR in a half-overwritten state.
local STAGING_DIR = "target/lock_staging"
os.execute("rm -rf '" .. STAGING_DIR .. "'")
os.execute("mkdir -p '" .. STAGING_DIR .. "'")

local failed = {}
for _, filename in ipairs(lockables) do
    local pins = corpus.pins[filename]
    local code, timed_out
    if flags_exe(pins.flags) then
        -- The ffi surface's lane: compile standalone, lock alm_out.ll.
        local _, to = run_case_exe(CASES_DIR .. "/" .. filename, pins.flags)
        timed_out = to
        code = compile_succeeded_exe() and captured_ir_exe() or nil
    else
        local _, to = run_case(CASES_DIR .. "/" .. filename, nil, false, pins.flags)
        timed_out = to
        code = compile_succeeded() and captured_ir() or nil
    end
    if not code then
        print(string.format("\27[31m✗\27[0m %s — compile failed (or emitted .ll empty): %s",
            filename, first_error(ERR, timed_out)))
        table.insert(failed, filename)
    else
        local dest = STAGING_DIR .. "/" .. filename:gsub("%.lua$", "") .. ".ll"
        local f = io.open(dest, "w")
        f:write(code)
        f:close()
    end
end

if #failed > 0 then
    os.execute("rm -rf '" .. STAGING_DIR .. "'")
    print(string.format("\27[31mLOCKDOWN ABORTED\27[0m — %d/%d failed: %s",
        #failed, #lockables, table.concat(failed, ", ")))
    print("Existing lock files in " .. LOCK_DIR .. "/ were left untouched.")
    os.exit(1)
end

-- ── The relock receipt (F10) ─────────────────────────────────────────
-- Ground rule 5: a relock is a reviewable event and must record what
-- moved. The old store is snapshotted (normalized, exactly as the
-- observatory's lock diff normalizes both sides) before the overwrite
-- erases it; every lock lands in exactly one bucket; the moved locks'
-- diffs and the complete manifest are written to target/relock/ —
-- which run.lua never wipes, so the receipt survives until the next
-- relock. Nothing here runs on the abort path above: a relock that
-- minted nothing changes nothing and leaves the prior receipt standing.
--
-- The git state is read once: reset.lua writes nothing git would see
-- (target/, lock/, *.ll are all ignored), so the tree's dirty state
-- at stamp time is the tree's state during the mint.

local head, dirty = git_head_and_dirty()
local stamp = (head or "?") .. (dirty and "-dirty" or "")

local old_store = {}
do
    local p = io.popen("ls '" .. LOCK_DIR .. "' 2>/dev/null")
    for line in p:lines() do
        if line:sub(-3) == ".ll" then
            old_store[line] = normalize_ir(read_file(LOCK_DIR .. "/" .. line))
        end
    end
    p:close()
end
local fresh_store = next(old_store) == nil

local new_set = {}
for _, n in ipairs(lockables) do new_set[n:gsub("%.lua$", "") .. ".ll"] = true end

local moved, added, identical, removed = {}, {}, {}, {}
for _, n in ipairs(lockables) do
    local ll = n:gsub("%.lua$", "") .. ".ll"
    if old_store[ll] == nil then
        table.insert(added, ll)
    elseif old_store[ll] == read_file(STAGING_DIR .. "/" .. ll) then
        table.insert(identical, ll)
    else
        table.insert(moved, ll)
    end
end
for ll in pairs(old_store) do
    if not new_set[ll] then table.insert(removed, ll) end
end
table.sort(moved); table.sort(added); table.sort(identical); table.sort(removed)

local RELOCK_DIR = "target/relock"
os.execute("rm -rf '" .. RELOCK_DIR .. "'")
os.execute("mkdir -p '" .. RELOCK_DIR .. "'")
for _, ll in ipairs(moved) do
    -- Both sides normalized; labeled like the observatory's lock diffs.
    local from, to = RELOCK_DIR .. "/.from.tmp", RELOCK_DIR .. "/.to.tmp"
    local f = io.open(from, "w") f:write(old_store[ll]) f:close()
    f = io.open(to, "w") f:write(read_file(STAGING_DIR .. "/" .. ll)) f:close()
    local p = io.popen(string.format(
        "diff -u -L 'lock/%s (old store)' -L 'lock/%s (this mint)' '%s' '%s'",
        ll, ll, from, to))
    local d = p:read("*a")
    p:close()
    os.remove(from)
    os.remove(to)
    f = io.open(RELOCK_DIR .. "/" .. ll .. ".diff", "w")
    if f then f:write(d) f:close() end
end

do
    local m = io.open(RELOCK_DIR .. "/index.txt", "w")
    if m then
        m:write(string.format("relock %s · origin %s · %d locks\n",
            os.date("%Y-%m-%d %H:%M:%S"), stamp, #lockables))
        if fresh_store then
            m:write(string.format("%d new (fresh store — no prior locks on disk)\n\n",
                #lockables))
        else
            m:write(string.format("%d moved · %d added · %d removed · %d identical\n\n",
                #moved, #added, #removed, #identical))
        end
        local function section(title, list, note)
            m:write(title .. ":\n")
            if #list == 0 then
                m:write("  (none)\n")
            else
                for _, ll in ipairs(list) do
                    m:write("  " .. ll .. (note and note(ll) or "") .. "\n")
                end
            end
            m:write("\n")
        end
        section("moved", moved, function(ll)
            return " — diff: target/relock/" .. ll .. ".diff"
        end)
        section("added", added)
        section("removed", removed)
        section("identical", identical)
        m:close()
    end
end

os.execute("mkdir -p '" .. LOCK_DIR .. "'")
for _, filename in ipairs(lockables) do
    local ll_name = filename:gsub("%.lua$", "") .. ".ll"
    local src = STAGING_DIR .. "/" .. ll_name
    local dest = LOCK_DIR .. "/" .. ll_name
    copy_file(src, dest)
end
os.execute("rm -rf '" .. STAGING_DIR .. "'")

do
    local expected = {}
    for _, n in ipairs(lockables) do expected[n:gsub("%.lua$", "") .. ".ll"] = true end
    local p = io.popen("ls '" .. LOCK_DIR .. "' 2>/dev/null")
    for line in p:lines() do
        if not expected[line] then
            os.remove(LOCK_DIR .. "/" .. line)
            print("removed orphan lock: " .. LOCK_DIR .. "/" .. line)
        end
    end
    p:close()
end

clean_artifacts()

do
    -- The origin stamp rides with the locks (a dotfile: the ls-based
    -- orphan sweeps never see it). run.lua's summary reads it back: a
    -- clean tree at this same commit is a self-check, and the `-dirty`
    -- suffix keeps a mint from posing as its commit's clean build
    -- (F10). The timestamp stays: two dirty relocks on one HEAD stay
    -- distinguishable (--verbose shows it).
    local f = io.open(LOCK_DIR .. "/.origin", "w")
    if f then
        f:write(string.format("%s locked %s\n", stamp, os.date("%Y-%m-%d %H:%M:%S")))
        f:close()
    end
end

if fresh_store then
    io.write(string.format("== relock: %d new (fresh store) · origin %s ==\n",
        #lockables, stamp))
else
    local buckets = {}
    if #moved > 0 then table.insert(buckets, string.format("%d moved", #moved)) end
    if #added > 0 then table.insert(buckets, string.format("%d added", #added)) end
    if #removed > 0 then table.insert(buckets, string.format("%d removed", #removed)) end
    if #identical > 0 then table.insert(buckets, string.format("%d identical", #identical)) end
    io.write(string.format("== relock: %d locks — %s · origin %s ==\n",
        #lockables, table.concat(buckets, ", "), stamp))
    local function detail(kind, list)
        if #list == 0 then return end
        local stems = {}
        for i = 1, math.min(5, #list) do stems[i] = list[i]:sub(1, -4) end
        local s = table.concat(stems, ", ")
        if #list > 5 then s = s .. string.format(" … (+%d more)", #list - 5) end
        io.write(string.format("   %s: %s\n", kind, s))
    end
    detail("moved", moved)
    detail("added", added)
    detail("removed", removed)
end
io.write("   receipt: target/relock/index.txt — diffs for every moved lock\n")
io.write("   baselines describe THIS build — a green run.lua now is a self-check,\n")
io.write("   not a drift receipt; the observatory restarts here\n")
