# alm — commands, flags and switches

The manual for every knob the toolchain has: the `alm` compiler, the battery
(`lua run.lua` / `lua reset.lua`), the case-file pins, and the `cargo test`
switches — including the ones no `--help` mentions.

Each entry answers three questions: *what does this do, what does it print,
and when do I reach for it?* The laws themselves and the open decisions live
in `STATUS.md`; this file only tells you how to check things.

Measured against `ac17ea0` (48): 460 cases, 330 locks, 1,210 goldens. The
counts move with the corpus; the commands do not.

## Contents

1. [The short version](#1-the-short-version)
2. [Build — why `--workspace` is mandatory](#2-build--why-workspace-is-mandatory)
3. [The compiler: `alm`](#3-the-compiler-alm)
4. [Environment variables](#4-environment-variables)
5. [Case files and pins](#5-case-files-and-pins-caseslua)
6. [The battery: `lua run.lua`](#6-the-battery-lua-runlua)
7. [Locks: relock and mint-new](#7-locks-relock-and-mint-new)
8. [Goldens and censuses](#8-goldens-and-censuses)
9. [`cargo test` directly](#9-cargo-test-directly)
10. [Recipes](#10-recipes)
11. [What the gate does not cover](#11-what-the-gate-does-not-cover)
12. [Directory map](#12-directory-map)

---

## 1. The short version

| You want to… | Type |
|---|---|
| build the compiler | `cargo build --release --workspace` |
| run the whole gate | `lua run.lua` |
| look at a few cases, fast | `lua run.lua --quick <substr>` |
| inspect one program | `target/release/alm --dump-ir <file>.lua` |
| land a new case | `lua run.lua --pin` |
| accept a deliberate IR change | `lua run.lua --relock`, then `lua run.lua` |

Run every harness command **from the repo root**. The scripts address
`cases/`, `lock/` and `target/` relatively to the working directory: from a
subdirectory of the repo they see an empty corpus (with a filter:
`filter matched no cases`), and from outside the repo they die at the first
cargo leg.

---

## 2. Build — why `--workspace` is mandatory

The root package is the compiler **library** only. The `alm` binary is the
`alm-driver` crate; the runtime is `alm-rt`. A plain `cargo build --release`
builds the library, exits 0, and silently produces no binary —
`target/release/alm` simply isn't there.

```sh
cargo build --release --workspace
```

The same trap sits under every cargo command. What a plain command at the
repo root actually covers:

| command | plain | with `--workspace` |
|---|---|---|
| `build --release` | the `alm` library + `alm-abi`. **No binary.** | all four crates → `target/release/alm` |
| `test` | 28 executables: the library's 77 unit tests + the 27 `tests/*.rs` binaries | 31: + the unit tests of `alm-abi` (5), `alm-rt` (28), `alm-driver` (15) |
| `clippy` | the `alm` library + `alm-abi`; never compiles `alm-rt` or `alm-driver`; `tests/` is not linted | all four crates; add `--all-targets` to lint `tests/` too |
| `+nightly miri test --lib` | the 77 compiler unit tests — and red under Miri's default isolation ([§11](#11-what-the-gate-does-not-cover)) | 110: + `alm-abi`'s 5 and the runtime's 28 — red the same way, the 77 are in it. `-p alm-rt` for the 28 alone: green as is |
| `fmt` | the whole workspace already | same |

The battery inherits two of these rows, the plain `test` and `clippy`
forms. Its `--miri` leg names both of its targets instead — see
[§11](#11-what-the-gate-does-not-cover).

### What the build produces

In `target/release/`:

| file | what |
|---|---|
| `alm` | the compiler |
| `libalm_rt.a` | the runtime, linked into every program `alm` builds |
| `libalm_async.so` | the async/coroutine sidecar, compiled by `alm-rt`'s build script from `crates/alm-rt/async/*.c` |

`alm` remembers the directory it was built in, so it finds its runtime
without configuration (`ALM_RUNTIME_DIR` overrides —
[§4](#4-environment-variables)).

### Prerequisites

| tool | needed for | note |
|---|---|---|
| `cargo`, `rustc` | everything | edition 2024 |
| `clang` + `lld` | building `alm-rt`; every `-o` build | the link command is fixed: `clang … -fuse-ld=lld` |
| `lua` | `run.lua`, `reset.lua` | on `PATH`. Any 5.x: the scripts carry a 5.1 shim for `os.execute`, and the full battery is green under `lua` 5.5, `lua5.4` and `luajit` |
| `lua5.4`, `luajit` | `cargo test` | the differential judge refuses other majors: it gates on the banners `Lua 5.4.` and `LuaJIT 2.1.` |
| `nm` | `cargo test` | `tests/rt_abi.rs` |
| nightly toolchain + `miri` | `lua run.lua --miri` only | runs `cargo +nightly miri test` |

Measured with rustc 1.99.1, clang 23.1.5, Lua 5.5.1 (harness), Lua 5.4.9,
LuaJIT 2.1.1795119671, and nightly 1.102.0-nightly (2026-12-02) with miri
(2026-12-02).

---

## 3. The compiler: `alm`

```
target/release/alm [flags] [mode] <file.lua> [words...]
target/release/alm --help
```

Three rules cover most surprises:

1. **Flags come before the source file.** Every word after it is a boundary
   argument, never a flag: `alm x.lua --help` hands `--help` to the program.
2. **`-o` is the build trigger.** Without it nothing is written — `--exe`
   on its own is still a check.
3. **One dump at a time.** Two `--dump-*` refuse with
   `pick one of --dump-tokens, --dump-ast, --dump-shape, --dump-ir or --dump-llvm`;
   a dump together with `-o` refuses with
   `a --dump-* mode prints and writes nothing — --output has nothing to name`.

### Modes

| mode | does | on success |
|---|---|---|
| *(none)* | **check**: the whole compile, front end through backend | silent, exit 0 |
| `--dump-tokens` | lex only: one token per line as `kind start..end` (byte spans) | the dump on stdout |
| `--dump-ast` | parse + desugar: one node per line, statements tagged `@line` | the dump on stdout |
| `--dump-shape` | the shape walk: sites with element type and layout verdict, then the ownership, ghost, fn-face and checker fact families | the dump on stdout |
| `--dump-ir` | the lowered IR: one instruction per line, registers `%vN`, blocks `bN` | the dump on stdout |
| `--dump-llvm` | the LLVM IR module a build would link, byte for byte | the dump on stdout |
| `-o <path>` · `--output <path>` · `--output=<path>` | **build**: compile, write `<stem>.ll` beside the artifact, link with clang, then the lane below | `Success! … written to <path>` |

A check or dump that is refused prints its diagnostics to **stderr**, exit 1,
nothing on stdout. A dump never writes a file.

Example — `s.lua`:

```lua
local t = {1, 2}
t[2] = t[0] + t[1]
print(#t)
print(t[2])
```

```text
$ alm --dump-ast s.lua                 # what the parser built
LocalDecl @1
  names: t
  TableCtor @1
    entry key: slot 0 (positional)
      Integer 1
    entry key: slot 1 (positional)
      Integer 2
IndexAssign @2
  obj:
    Identifier t
  …

$ alm --dump-ir s.lua                  # what the lowerer emitted
program: entry lib
block b0
  %v0 = bind-args
  %v1 = table-new elem Int esize 8 flags 0x00
  …
  %v9 = table-get %v1[%v11] : elem Int
  %v8 = add %v9 %v12 : Int
  …
  %v15 = tbl-len %v1
  print %v15:Int
  …
  table-free %v1
  ret null
```

(`…` marks lines left out here; the real dumps are complete.)

### Surface flags

These five decide what the language *means*. Each is a declared toggle: a
value outside its list is a refusal, not a number to coerce.

| flag | values (default first) | decides |
|---|---|---|
| `--index-base=` | `0` \| `1` | the key the first positional table-constructor entry gets |
| `--for-limit=` | `exclusive` \| `inclusive` | whether a `for` loop's limit is itself visited |
| `--len=` | `reserve` \| `run` | what `#t` answers: the reserve's stamp, or the border of the contiguous run |
| `--div=` | `const` \| `runtime` | the integer `//` and `%` divisor law. `const`: only a compile-time non-zero constant — a runtime divisor or `0` is a compile-time refusal. `runtime`: any divisor behind a zero guard, Lua's law — `1 // 0` is a runtime error |
| `--floor-div=` | `allow` \| `refuse` | whether `//` parses at all |

Two explicit flags of the same family: the last one wins.

### Presets: `--compat=alm|lua5.4|luajit`

A preset is shorthand for all five flags at once:

| preset | `--index-base` | `--for-limit` | `--len` | `--floor-div` | `--div` |
|---|---|---|---|---|---|
| `alm` — identical to no flags | `0` | `exclusive` | `reserve` | `allow` | `const` |
| `lua5.4` | `1` | `inclusive` | `run` | `allow` | `runtime` |
| `luajit` | `1` | `inclusive` | `run` | `refuse` | `runtime` |

**Conflict law.** A preset and an explicit flag of the same family must
agree, in either order, and two presets must agree with each other.
Disagreement is refused before anything compiles:

```text
$ alm --compat=alm --div=runtime t.lua
alm compiler error: --compat=alm sets --div=const, which conflicts with the explicit --div=runtime

$ alm --compat=lua5.4 --compat=luajit t.lua
alm compiler error: --compat=luajit sets --floor-div=refuse, which conflicts with --compat=lua5.4's --floor-div=allow
```

`--compat=lua5.4 --index-base=1` is fine: they agree.

### Driver flags

| flag | effect |
|---|---|
| `--exe` | link a standalone executable instead of a shared library. Also a compile-time law: `ffi.load` is refused on the library lane — `alm compiler error: ffi.load is --exe-only — a shared object may not load shared objects (…)` |
| `--lib` | the default lane. `--exe` / `--lib`: last one wins |
| `-o`, `--output` | the artifact path — and the build trigger. Defaults: `libalm_out.so`, or `alm_out` with `--exe`. A missing directory is created; a directory as the path is refused |
| `--module-root=DIR` | anchors the module tree: `require("a.b")` resolves to `DIR/a/b.lua`. Pipeline configuration, not a surface flag |
| `-h`, `--help` | the usage text, exit 0 |
| `--debug` | **not in `--help`.** Links at `-O0` with `-fno-omit-frame-pointer -fno-inline` instead of `-O3` — the dev-loop build for tracing generated code in a debugger. Every build carries `-g` |
| `--verbose` | **not in `--help`.** clang's stdout and stderr are inherited by the console. clang's stderr already rides through on a failed link, so in practice this changes nothing on a clean link |

### The two build lanes

| | library lane (default) | executable lane (`--exe`) |
|---|---|---|
| artifact | `libalm_out.so` | `alm_out` |
| who runs the program | **`alm` itself, immediately**: after the link it `dlopen`s the library and calls `alm_exec` | nobody — run the executable yourself |
| script output | `alm`'s stdout, after the `Success!` banner | the executable's stdout |
| boundary arguments | the words after the source, on the `alm` command line | the executable's own command line; words on the `alm` command line are ignored |
| a runtime death | aborts the `alm` process, exit 134 | the executable aborts, exit 134 |
| host report | `[alm host] boundary: alm_exec returned …` on stderr | none |

For `hello.lua` = `print("hi")`:

```text
$ alm -o hello.so hello.lua                      # library lane
Success! Shared library written to hello.so
hi
[alm host] boundary: alm_exec returned null      # ← stderr; the lines above are stdout

$ alm --exe -o hello hello.lua                   # executable lane: builds, runs nothing
Success! executable written to hello
$ ./hello
hi
```

Both lanes write the LLVM IR sibling `<stem>.ll` beside the artifact before
linking, so it is still there to inspect after a failed link.

### Boundary arguments

A program reads its arguments from the table `arg`. The compiler infers
**one** element kind for the whole table from how the program uses it —
Integer, Float, Boolean, String or Any — and prints it at the top of
`--dump-ir`:

```text
program: entry lib · boundary Int
program: entry exe · takes-arg true · boundary Int
```

`Any` classifies each word on its own (`7` int, `2.5` float, `true` bool,
anything else a string). A word that does not fit the kind is refused on the
library lane, exit 1:

```text
alm host error: boundary args must be integers (64-bit), got 'seven' — the arg table is Table<Integer>
```

### Reading results

| exit / stream | meaning |
|---|---|
| **0** | clean check, dump printed, build linked |
| **1** | refused: a CLI error, a compile diagnostic, a failed link, a bad boundary word |
| **134** (SIGABRT) | the program died at runtime |
| stderr `line N: <Kind> Error: <text>` | a compile diagnostic. Kinds: `Syntax`, `Type`, `Scope`, `Lifetime`, `Lower`, `Table Bounds` |
| `alm compiler error: …` | a usage or CLI refusal, or the source file could not be read |
| `alm driver error: …` | the clang link or a write failed |
| `alm host error: …` | the boundary host could not load the library or pack the arguments |
| `alm runtime error: …` | the program's runtime death — e.g. `attempt to perform 'n/0' (integer division by zero)`, `attempt to index a nil value (null table row)`, `assertion failed! …` |
| `alm fatal: …` | a runtime memory-safety fatal — e.g. `store through a released row — …`, `ffi call on a null library handle` |
| `alm leak error: N allocation(s) leaked at exit` | at exit, when the zero-leak contract is violated |

---

## 4. Environment variables

| variable | read by | active when | effect |
|---|---|---|---|
| `ALM_DBG` | compiler | set, any value | compiler-internal traces on stderr (`[fixpoint] pass N`, `[shape-join] …`, `[arith] …`, `[idx] …`, `[field] …`, `[lower] …`). stdout and exit code unchanged |
| `ALM_OMNI` | compiler | set, any value | the omni watcher: an observer of the scope law. `[omni]` events and a report on stderr — `[omni] events: N · trips: orphan-burial A (hard) · root-drag B (soft) · chain-freeze C (hard)`. stdout and exit code unchanged. The values `dump`, `all` or `1` add the bulky stage dumps |
| `ALM_OMNI_STRICT` | compiler | set, with `ALM_OMNI` | a hard trip (orphan-burial, chain-freeze) becomes a panic at report time. Alone it does nothing |
| `ALM_VM` | runtime | value is `off` or `0` | tables stay on malloc/realloc at every size instead of moving into a page reservation once they pass 1 MiB. Program output unchanged |
| `ALM_RT_DUMP` | runtime sidecar | set, even empty | prints the exec registry on stderr at exit: `--- ALM EXEC REGISTRY (1 registered) ---`, one line per exec |
| `ALM_RUNTIME_DIR` | `alm` driver | set | overrides where the link looks for `libalm_rt.a` and `libalm_async.so` |
| `CC` | `alm-rt` build script | set | the C compiler for the async sidecar (default `clang`) |

---

## 5. Case files and pins (`cases/*.lua`)

Every `cases/*.lua` is a case — top level only; `cases/modules/` holds the
`require` fixtures. A case declares its expected behaviour in **pin lines**:
comments of the form `-- KEY: value`, by convention at the top of the file.

### The pin grammar

| pin | meaning |
|---|---|
| `-- EXPECT: <line>` | one line of the program's **stdout**. Several pins = whole stdout, in order, nothing extra |
| `-- EXPECT_BUILD_FAIL: <text>` | a substring the compiler's **stderr** must contain when it refuses the program |
| `-- EXPECT_PANIC: <text>` | a substring the runtime's **stderr** must contain when the program dies |
| `-- ARGS: <words>` | the boundary arguments (the `arg` table) |
| `-- FLAGS: <flags>` | this case's compiler flags: surface flags, `--compat=`, `--exe`, `--module-root=…` |
| `-- XFAIL: <reason>` | the case's gate failures are expected today. The reason names the law that should fix it, and may continue over the following `--` comment lines until a blank line, a code line, or another pin |
| `-- EXPECT_LUA54: <line>` | stdout, line for line, under `--compat=lua5.4`. Read only by the Lua judge ([§9](#9-cargo-test-directly)); the battery ignores it |

### The three lanes

The pins put every case in exactly one lane:

| lane | a case is in it when | it must |
|---|---|---|
| **positive** | no `EXPECT_BUILD_FAIL`, no `EXPECT_PANIC` | compile; run with exit 0; print exactly its `EXPECT` lines (a pinless positive only needs a clean compile and a zero exit); leak nothing — an `alm leak error:` fails it |
| **negative** | ≥ 1 `EXPECT_BUILD_FAIL` | fail to compile; not time out (120 s); not panic (an ICE is its own failure); stderr contains every `EXPECT_BUILD_FAIL` text |
| **panic** | ≥ 1 `EXPECT_PANIC`, no `EXPECT_BUILD_FAIL` | compile; die at runtime; stderr contains every `EXPECT_PANIC` text; match its `EXPECT` lines — the output printed before the death. Not leak-gated |

Every positive and panic case is also built and run a second time as a
standalone executable (`--exe`) and must behave identically — its **exe
twin**. A case whose `FLAGS` already contain `--exe` rides the executable
lane only.

A malformed case turns the battery red — on every run, filter or not,
before anything is compiled:

- both `EXPECT_BUILD_FAIL` and `EXPECT_PANIC` in one file;
- a negative case that also carries `EXPECT` pins;
- a duplicate `ARGS`, `FLAGS` or `XFAIL`;
- an unknown pin keyword. `-- XFIAL: …` or `-- EXPECT_FOO: …` is reported,
  never silently dropped.

### Rules of the grammar

- **Flush-left.** The battery's parser tolerates leading blanks, but the
  Rust tests that read `-- FLAGS:` and `-- EXPECT_BUILD_FAIL:` recognize
  them only on a line that begins exactly with `-- `.
- After the colon, `EXPECT…` pins strip exactly **one** space
  (`-- EXPECT:  x` pins ` x`); the other keys strip all blanks.
- Only `EXPECT…` may carry digits in its tail (`EXPECT_LUA54`); every other
  key is capitals and underscores.
- `--module-root=` is relative to the repo root
  (`-- FLAGS: --module-root=cases/modules`).

### One case per lane

Positive, with arguments:

```lua
-- ARGS: 5 2.5 true world
-- EXPECT: 5
-- EXPECT: 2.5
-- EXPECT: true
-- EXPECT: world
print(arg[0])
print(arg[1])
print(arg[2])
print(arg[3])
```

Negative — the compiler must refuse, and say this:

```lua
-- FLAGS: --compat=luajit
-- EXPECT_BUILD_FAIL: Syntax Error: '//' is not on this surface — LuaJIT has no floor division; pass --floor-div=allow
local a = 17
local b = 5
print("Int Ops:", a + b, a - b, a * b, a / b, a // b, a % b)
```

Panic — it must compile, print, then die saying this:

```lua
-- EXPECT: before the divide
-- EXPECT_PANIC: alm runtime error: attempt to perform 'n/0' (integer division by zero)
-- FLAGS: --div=runtime
print("before the divide")
print(1 // 0)
```

### XFAIL: the expected-failure envelope

While an `-- XFAIL:` pin stands, every gate failure of that case is
*expected*: archived under `target/failures/<case>.<gate>.xfail/`, indexed
in `index.txt` as `XFAIL`, never fatal to the run. `--verbose` prints one
line per xfail case.

- **Runtime-aspirational only.** An xfail positive must compile today — a
  relock aborts on one that does not. A guard that should reject a compile
  belongs in the negative lane, where xfail means "the guard does not fire
  yet".
- **XPASS** — the pin's gates all came back green, so the law it waited for
  has landed. A yellow notice, always printed, never fatal: flip the pin
  and relock.

---

## 6. The battery: `lua run.lua`

```text
Usage: lua run.lua [SUBSTR ...] [FLAGS]
```

| flag | effect |
|---|---|
| `SUBSTR …` (positional) | only the cases whose file name contains any `SUBSTR` (plain substring). Skips the `cargo test` leg (`leases ? (unchecked)`), turns missing locks into notices, skips the stray-lock sweep. Exit 1 when nothing matches |
| `--quick` | `--no-fmt --no-clippy --no-exe --no-test`: the corpus only. The build leg still runs |
| `--no-fmt` · `--no-clippy` · `--no-test` | skip that hygiene leg |
| `--no-exe` | skip the standalone twins |
| `--no-lock` | skip the byte-compare against `lock/` and the stray-lock sweep |
| `--verbose` | after the verdict: one line per xfail case (the gate errors, then the pin reason), one line per open lease, and the lock origin's timestamp in the summary |
| `--miri` | an extra leg after the test leg, two commands in order: `cargo +nightly miri test -p alm-rt --lib --quiet` — the runtime's 28 unit tests under Miri, isolation on, the UB oracle; then `MIRIFLAGS=-Zmiri-disable-isolation cargo +nightly miri test -p alm --lib --quiet` — the compiler's 77, isolation off, and why: [§11](#11-what-the-gate-does-not-cover). Output in `target/miri_out.txt`, the second command appending. Not gated by a filter |
| `--cases DIR` | an external corpus (top-level `.lua` files), lockless by design: no lock compare, no lock notices, no origin segment |
| `--relock` | delegate to `reset.lua` (rewrite every baseline), then exit |
| `--pin` | the mint-new chain for a new case — [§7](#7-locks-relock-and-mint-new) |

- **`--relock` and `--pin` must each stand alone.** With any other flag or
  filter they refuse and exit 1 before touching anything.
- **`--help` / `-h` is not a flag.** It prints the usage, then
  `unknown flag: --help`, and exits 1 — as does any unknown `--flag`.
- Flags and filters may appear in any position.
- The header's mode names only what constrains the run: `quick`, `no-lock`,
  `miri`, `filter:<substr,…>`, `+`-joined. `--no-exe` or `--no-test` on
  their own still read `full`.

### What the zero-arg run does, in order

| # | leg | command | skippable |
|---|---|---|---|
| 1 | fmt | `cargo fmt --check` | `--no-fmt` |
| 2 | **build** | `cargo build --release --workspace --quiet` | never |
| 3 | clippy | `cargo clippy --release --quiet -- -D warnings` | `--no-clippy` |
| 4 | test | `cargo test --release --quiet`, then the open leases are counted | `--no-test`, or any filter |
| 5 | miri | `cargo +nightly miri test -p alm-rt --lib --quiet`, then `MIRIFLAGS=-Zmiri-disable-isolation cargo +nightly miri test -p alm --lib --quiet` | only runs with `--miri` |
| 6 | corpus | the positive, negative and panic lanes | — |
| 7 | exe twins | every positive and panic case again, as `--exe` | `--no-exe` |
| 8 | locks | missing locks; a full run also sweeps `lock/` for strays | `--no-lock`, `--cases` |

A red hygiene leg (1–5) prints `✗ …` with the first lines of its output,
then exits 1 before the corpus runs. The whole output of the test and miri
legs stays in `target/test_out.txt` and `target/miri_out.txt`.

### Reading the output

Quiet when green: the header and a two-line summary.

```text
alm battery · ac17ea0 · full
  ALL GREEN — 314+130+13 · 327 exe twins · lock 330/330
              · origin b9fe06a-dirty (2 commits back) · test+fmt+clippy clean · xfail 3 (target/failures/index.txt) · leases 1 (target/leases/)
```

| segment | reads as |
|---|---|
| `alm battery · <commit>[-dirty] · <mode>` | the commit the battery ran at. `-dirty`: `git status --porcelain` is non-empty, untracked files included. Mode `full`, or `+`-joined `quick`, `no-lock`, `miri`, `filter:<substr,…>` |
| `314+130+13` | positive + negative + panic cases that passed |
| `327 exe twins` | positive + panic cases that behaved the same as executables |
| `lock 330/330` | identical / compared. `(+N abort-xfails, held by ll_locks)` — xfail cases whose run died before the IR could be compared; `+N missing` — a lockable case with no baseline |
| `origin <hash>[-dirty] (N commits back)` | the commit the lock store was minted at. `(self-check)` instead: the store came from this very clean commit, so a green lock result only proves the build reproduces |
| `test+fmt+clippy clean`, `miri` | the hygiene legs that ran |
| `xfail 3 (target/failures/index.txt)` | expected-failure envelopes; the record is the file |
| `leases 1 (target/leases/)` | open `known_lease/*` pins ([§9](#9-cargo-test-directly)). `leases ? (unchecked)`: the test leg did not run |
| `census N uncommitted (tests/census/)` | only when git sees changed census snapshots |

A filtered run says so, and owes you a full one:

```text
alm battery · ac17ea0 · quick+filter:int_tables
  GREEN (filtered 2/460 by 'int_tables') — a full zero-arg run is still owed · xfail 1 (target/failures/index.txt) · leases ? (unchecked)
```

Exit code: **0** green (xfail envelopes included), **1** any unexpected
failure, an unknown flag, or a red hygiene leg.

The summary line is coloured; the header line is deliberately plain so it
survives a paste between agents.

### Where the evidence is

The console prints one line per failure and never a diff. The whole story
is archived, fresh for each run:

| path | holds |
|---|---|
| `target/failures/<case>.<gate>/` | one red gate: `reason.txt`, `out.txt`, `err.txt`, `ir.ll`, plus `want.txt` / `got.txt` (an EXPECT mismatch) or `lock-diff.txt` / `lock-from.txt` / `lock-to.txt` (lock drift) |
| `target/failures/index.txt` | the run's whole `FAIL` / `XFAIL` / `XPASS` record, reasons whole, sorted by case |
| `diff/<case>.ll` (+ `.fromlock`) | this run's normalized IR; the lock's side too, when it drifted |
| `target/test_out.txt` | the test leg's full output |
| `target/miri_out.txt` | the miri leg's full output — both its commands, in order |
| `target/build_err.txt` | the cargo legs' shared stderr file — each leg overwrites it |

---

## 7. Locks: relock and mint-new

A **lock** is the normalized `.ll` of one lockable case — every positive and
every panic case; negatives are compile refusals and are never locked. The
store lives in `lock/`, minted by `reset.lua` from a release build. Every
battery run re-emits each lockable case and byte-compares it: drift means a
refactor changed what the compiler emits.

Two normalizations, applied to both sides, keep locks portable: the
`!DIFile` directory becomes `<CASES_DIR>`, and on `!DI…` metadata definition
lines only, `line:` / `scopeLine:` become `<LINE>` — so editing a comment or
pin header in a case is not drift.

| command | rewrites | when |
|---|---|---|
| `lua run.lua` | nothing | every run: the comparison |
| `lua run.lua --relock` — same as `lua reset.lua` | every lock, `lock/.origin`, the receipt | the emitted IR changed **on purpose**, or a case was added or removed |
| `lua run.lua --pin` | only baseline-less locks, only absent goldens, the four census snapshots | landing a new case |

### Relock

```sh
lua run.lua --relock        # or: lua reset.lua
lua run.lua                 # verify
```

Stages every lock in `target/lock_staging/` first: one compile failure
aborts with nothing written. Sweeps orphan locks whose case is gone. Then:

```text
== relock: 330 locks — 330 identical · origin ac17ea0 ==
   receipt: target/relock/index.txt — diffs for every moved lock
   baselines describe THIS build — a green run.lua now is a self-check,
   not a drift receipt; the observatory restarts here
```

The bucket list reads `N moved, N added, N removed, N identical` for the
buckets that are non-empty. On an empty store:
`== relock: 330 new (fresh store) · origin <hash> ==`.

- The receipt `target/relock/index.txt` buckets every lock — moved, added,
  removed, identical — and names a `.diff` per moved lock. The battery never
  wipes `target/relock/`.
- `lock/.origin` records `<commit>[-dirty] locked <time>`; `-dirty` when the
  tree it minted from was unclean.
- `lua reset.lua` accepts one other word, `run`, which is the **same full
  relock** — not a dry run. Any other argument prints the usage and exits 1.

### Mint-new: `lua run.lua --pin`

For a new case, a full relock re-mints 330 locks to add one. `--pin` adds
only what is missing and leaves every held baseline to the observatory. It
runs four steps and stops at the first red one:

| # | step | what it writes |
|---|---|---|
| 1 | `lua reset.lua --new` | a lock for each case that has none; held locks and `.origin` untouched |
| 2 | `ALM_BLESS_NEW=1 cargo test --release --quiet --no-fail-fast --test walk_goldens --test parse_goldens --test ir_goldens` | only an absent golden. A held golden that differs is drift, and the chain goes red naming the file |
| 3 | `ALM_CENSUS_BLESS=1 cargo test --release --quiet --no-fail-fast --test ir_skeleton --test omni_watch --test ownership_sweep --test lua_judge` | the four census snapshots. **Not new-only**: a new case always moves census lines, so read the `census …: N lines moved` lines it prints — that print is the receipt |
| 4 | `lua run.lua` | the full battery; its green line closes the chain |

Each step's console output is its receipt; nothing is redirected. A real
run, landing one case:

```text
alm battery · ac17ea0-dirty · pin
== mint-new: 1 added · 330 untouched (not re-minted) · origin ac17ea0-dirty ==
   added: zz_pin_probe
…
IR goldens born (new-only): 1
bless-new: wrote 1 golden(s) under tests/goldens/ast/ — held goldens were compared, not rewritten
walk goldens (new-only): wrote 1 absent golden(s) (8 pre-walk refusals)
census ir_symbols: 14 lines moved
− calls 6751
+ calls 6753
…
census judge_classes: 1 lines moved
+ zz_pin_probe.lua
…
alm battery · ac17ea0-dirty · full
  ALL GREEN — 315+130+13 · 328 exe twins · lock 331/331
              · origin ac17ea0 (0 commits back) · test+fmt+clippy clean · … · census 4 uncommitted (tests/census/)
```

---

## 8. Goldens and censuses

Two more frozen stores live under `tests/`: the goldens (untracked) and the
censuses (tracked). Each is written only by its own switch.

### Goldens — `tests/goldens/`

| family | directory | frozen by | holds |
|---|---|---|---|
| ast | `tests/goldens/ast` | `parse_goldens` | `--dump-ast` of every case the front end accepts |
| shape | `tests/goldens/shape` | `walk_goldens` | `--dump-shape` of every front-clean case; a refusal is frozen as a `diagnostics:` block |
| ir | `tests/goldens/ir` | `ir_goldens` | the lowered IR of every locked case |

Line markers are masked on both sides of each comparison (`@7`, `@line 7`,
`line 7:`, `at line 7` → `<LINE>`), so a comment or pin edit never moves a
golden. The stored files keep their real line numbers.

### Censuses — `tests/census/`

A census is what the battery *measured* over the corpus, frozen as text.
Never hand-typed: a snapshot's diff is the receipt.

| snapshot | frozen by | holds |
|---|---|---|
| `ir_symbols.txt` | `ir_skeleton` | totals over the clean locks (`calls`, `brs`, `rets`, `phis`, `lines`, how many carry a string register or an arg kind), then one row per runtime symbol: in how many locks it is called, and how often |
| `judge_classes.txt` | `lua_judge` | which cases the judge skipped, and why — names, not counts |
| `omni_events.txt` | `omni_watch` | the watcher's event count per case |
| `ownership.txt` | `ownership_sweep` | exit-fate family counts per case |

### Blessing

A red golden or census run means something moved. Find out what before
blessing — a re-bless is never the answer to an unexplained diff.

| to write | command |
|---|---|
| one golden family | `ALM_BLESS=1 cargo test --release --test parse_goldens` (or `walk_goldens`, `ir_goldens`) |
| all three | `ALM_BLESS=1 cargo test --release --workspace` |
| the four censuses | `ALM_CENSUS_BLESS=1 cargo test --release --test ir_skeleton --test omni_watch --test ownership_sweep --test lua_judge` |

The census bless prints every moved line; the snapshots' git diff is owed a
derivation in the log entry, and the battery's summary says
`census N uncommitted (tests/census/)` until it is committed.

> Lines like `census t: 2 lines moved` / `+ a` in any `cargo test` log are
> noise, not movement: they come from the census module's own unit test,
> which exercises the bless law on a scratch directory.

---

## 9. `cargo test` directly

### Which compiler does a test run?

Three answers, and `cargo test` itself builds only the third:

| resolver | used by | resolves to | built by |
|---|---|---|---|
| `ALM_BIN`, else `target/release/alm` | `lua_judge`, `omni_watch`, `front_parity` | the release binary | **only** `cargo build --release --workspace` |
| the `alm` beside the test executable (`target/<profile>/alm`) | `len_run_pins`, `neg_key_pins` | the binary in the test's own profile | **only** `cargo build --workspace` in that profile |
| in-process | every other test | the library the test binary was linked against | `cargo test` |

Two consequences:

- **After changing the compiler, `cargo build --release --workspace` before
  `cargo test`** — or three test binaries judge the previous build.
- **`cargo test` never produces `target/debug/alm`**, with or without
  `--workspace`: cargo builds the driver's binary only as a hashed unit-test
  executable in `target/debug/deps/`. A debug-profile `cargo test` needs a
  debug `cargo build --workspace` first; the release profile is covered
  because the workspace build already made `target/release/alm`.

### Switches

| variable | effect |
|---|---|
| `ALM_BLESS=1` | the three golden tests **write** missing or drifted goldens instead of failing |
| `ALM_BLESS_NEW=1` | mint-new: write only an *absent* golden; a drifted held golden stays red |
| `ALM_CENSUS_BLESS=1` | the four census tests **rewrite** their snapshot and print the moved lines |
| `ALM_CASES_DIR=DIR` | the tests read the corpus from `DIR` (default `cases/`) |
| `ALM_BIN=<path>` | the judge and the omni watcher run this compiler (default `target/release/alm`) |
| `ALM_CENSUS_DIR=DIR` | where the census snapshots live (default `tests/census/`) |

The three bless switches need a **non-empty** value — `ALM_BLESS=` switches
nothing on. (The compiler's own `ALM_*` variables in
[§4](#4-environment-variables) are the opposite: presence alone is enough.)

### The test binaries

| binary | checks | needs |
|---|---|---|
| `analysis_pins` | the pre-analyzer censuses: identity, attribution | |
| `corpus_lex_sweep` | every corpus file lexes; the token-kind set is frozen | |
| `corpus_mutation_sweep` | ~2,925 line mutants of every compiling case: the compiler never crashes | |
| `token_soup` | the same law over token-stream mutants | |
| `desugar_pins` | the desugar latches and sugars | |
| `fast_lane_pins`, `fast_lane_sweep` | the fill-loop conversion laws; the lane facts are a pure function of the source | |
| `front_parity` | the front-end refusal catalog is byte-exact and complete; parse determinism | release `alm` |
| `ir_goldens` | lowered IR = `tests/goldens/ir` | `lock/`, goldens |
| `walk_goldens` | `--dump-shape` = `tests/goldens/shape` | goldens |
| `parse_goldens` | `--dump-ast` = `tests/goldens/ast`; the AST node-kind set | goldens |
| `ir_skeleton` | the lock projection against frozen counts · **census `ir_symbols`** | `lock/` |
| `ll_locks` | every emitted `.ll` equals its lock | `lock/` |
| `ll_elem_congruence`, `ll_h12_pins`, `ll_misc_pins`, `seam_pins` | `.ll` text laws; closure instantiation; the one diagnostic formatter; single-site seams | |
| `rt_abi` | every symbol a locked module calls is declared · the ABI registry | `lock/`, `nm` |
| `preset_pins` | `--compat=` compiles byte-identically to the explicit flags | `lock/` |
| `len_run_pins`, `neg_key_pins` | `--len=run` at runtime; negative-key routing | the `alm` beside the tests |
| `lua_judge` | the differential judge against `lua5.4` + `luajit` · **census `judge_classes`** | release `alm`, `lua5.4`, `luajit` |
| `omni_watch` | the watcher is a pure observer · **census `omni_events`** | release `alm` |
| `ownership_pins`, `ownership_sweep` | the exit-fate laws: temps, scope death, return/break edges · **census `ownership`** | |
| `walk_purity` | the walk-pins lever changes nothing observable | |
| `codegen_xfail_pins` | documentation only (no tests): the lease registry | |

Unit tests: the library's 77 (lexer, CLI, surface, presets, dumps, backend),
`alm-abi`'s 5, `alm-rt`'s 28 (the runtime's safety tests) and
`alm-driver`'s 15 (CLI refusals, link smokes). The last three run only
under `--workspace` or `-p`.

### Leases: `known_lease/*`

A lease pins a **known defect** in Rust (`tests/common/xfail.rs`). The test
asserts the *correct* behaviour and is expected to fail. While the defect
stands it leaves an empty marker at `target/leases/<lease>`, which the
battery counts (`leases N`). The day the body passes, `cargo test` fails
naming the lease: retire it, add the corpus case that pins the fixed law,
re-bless.

### The Lua judge

`lua_judge` runs each case under `lua5.4` and `luajit` from its own scratch
directory, and under alm's release binary. Where both runtimes agree, alm
must agree. Everything it does not judge is catalogued, never skipped
silently: cases real Lua cannot run, divergences by dialect law (each
re-probed through `alm --compat=lua5.4`, which must print the case's
`EXPECT_LUA54` pins), and the one runtime split (`main_diff`). The skip
classes are named in `tests/census/judge_classes.txt`. About half a minute
per battery.

---

## 10. Recipes

### Fresh clone — bootstrap once

`lock/` and `tests/goldens/` are untracked on purpose, so a fresh clone
cannot pass `cargo test` until they exist:

```sh
cargo build --release --workspace              # target/release/alm + the runtime
lua reset.lua                                  # mints lock/  —  or: lua run.lua --relock
ALM_BLESS=1 cargo test --release --workspace   # births tests/goldens/, runs all 31 executables
lua run.lua                                    # the gate
```

> `STATUS.md` §1 writes the third step as `ALM_BLESS=1 cargo test`. On a
> fresh clone that stops red — 3 failures in `len_run_pins` with
> `No such file or directory` — because a debug-profile `cargo test` never
> produces the plain `target/debug/alm` those tests run
> ([§9](#9-cargo-test-directly)). It passes only in a tree where a debug
> `cargo build --workspace` ran some time before. For the debug profile:
> `cargo build --workspace && ALM_BLESS=1 cargo test`.

### The loop after a compiler change

```sh
cargo build --release --workspace
lua run.lua --quick <substr>      # seconds: the cases you care about
lua run.lua                       # the gate, before you call it done
```

### One case, by hand

```sh
C=cases/require_chain.lua
F="$(sed -n 's/^-- FLAGS: //p' $C)"       # the case's own flags

target/release/alm $F $C                   # check: silent, exit 0
target/release/alm $F --dump-ast $C        # what the parser built
target/release/alm $F --dump-shape $C      # what the analyzer decided
target/release/alm $F --dump-ir $C         # what the lowerer emitted
target/release/alm $F --dump-llvm $C       # what clang will link
target/release/alm $F --exe -o /tmp/prog $C && /tmp/prog

lua run.lua --quick --verbose require_chain
```

Hand the case's `-- FLAGS:` to every command: a `require` case is refused
without its `--module-root`, and a case's pins hold only under its own
surface. (`--dump-ast` is the one exception — the AST is pre-splice.)

Build from a scratch directory — `alm` drops its artifacts and `.ll` into
the working directory.

### A red run

1. The console line names the gate and the case: `✗ [lock] x.lua — BYTE DRIFT …— target/failures/x.lock`.
2. Open that directory: `reason.txt` first, then `want.txt` / `got.txt` or `lock-diff.txt`.
3. `target/failures/index.txt` has every failure, reasons whole.

To keep working on the corpus while a hygiene leg is red: `--no-test`,
`--no-clippy`, or `--quick`.

### Landing a new case

```sh
# 1. write cases/<name>.lua with its pins (§5)
lua run.lua --quick <name>        # 2. iterate until green (a missing lock is only a notice here)
lua run.lua --pin                 # 3. mint its lock, its goldens, the censuses, then the full battery
```

A zero-arg `lua run.lua` with an unpinned new case is red at the test leg,
by design, and writes nothing:

```text
the lock store and the lockable cases disagree —
  missing locks: ["<name>"]
```

After `--pin`, commit the case **and the four changed
`tests/census/*.txt` snapshots** — they are tracked, and the summary says
`census 4 uncommitted (tests/census/)` until you do. The new lock and
goldens are untracked; they stay local.

### A deliberate change to the emitted IR

```sh
lua run.lua --relock              # every lock re-minted from this build
cat target/relock/index.txt       # what moved: the receipt — review it
lua run.lua                       # self-check: the summary says origin <hash> (self-check)
```

Relock once the change is committed: a relock from a dirty tree stamps the
origin `-dirty`, and the summary never calls it a self-check. Relock only
for wanted drift — an unexplained `BYTE DRIFT` is a finding, not a relock.

### Against real Lua, by hand

```sh
lua5.4 cases/x.lua; luajit cases/x.lua                       # the arbiters
target/release/alm --compat=lua5.4 --exe -o /tmp/x cases/x.lua && /tmp/x
```

Or leave it to the judge: `cargo test --release --test lua_judge`.

### An external corpus

```sh
lua run.lua --cases <dir> --quick
```

Top-level `.lua` files, the same pin grammar, no locks. To give it locks,
copy it into `cases/` and relock.

### Watching the analyzer

```sh
ALM_OMNI=1 target/release/alm --dump-shape f.lua >shape.txt 2>omni.txt   # scope-law events + report
ALM_DBG=1  target/release/alm --dump-ir    f.lua 2>dbg.txt               # fixpoint passes, joins
```

### The two runtime worlds

```sh
./prog                  # tables past 1 MiB live in a page reservation
ALM_VM=off ./prog       # …or stay on malloc; A/B one binary
ALM_RT_DUMP=1 ./prog    # the exec registry at exit
```

---

## 11. What the gate does not cover

`lua run.lua` runs two cargo legs without `--workspace` ([§2](#2-build--why-workspace-is-mandatory)), and its opt-in `--miri` leg splits Miri's run in two. What that leaves unchecked, and the command that checks it:

| the gate's leg | actually covers | left out | the command that covers it |
|---|---|---|---|
| `cargo test --release` | 28 executables: the library's unit tests + `tests/*.rs` | **48 unit tests**: `alm-rt`'s 28 (the runtime's safety tests), `alm-driver`'s 15 (CLI refusals, link smokes), `alm-abi`'s 5 | `cargo test --release -p alm-abi -p alm-rt -p alm-driver` — green at `ac17ea0` |
| `cargo clippy --release` | the `alm` library + `alm-abi` | `alm-rt`, `alm-driver`, and all of `tests/` | `cargo clippy --release --workspace --all-targets -- -D warnings` — red at `ac17ea0` on one finding, `collapsible_if` at `tests/common/skeleton.rs:174`; the member crates are clean |
| `--miri`, first command: `cargo +nightly miri test -p alm-rt --lib` | the runtime's 28 unit tests, interpreted with isolation on — the UB oracle | `alm-abi`'s 5 | `cargo +nightly miri test -p alm-abi --lib` — 5 passed with isolation on at `e61b3be` |
| `--miri`, second command: `MIRIFLAGS=-Zmiri-disable-isolation cargo +nightly miri test -p alm --lib` | the compiler's 77 unit tests, interpreted — with isolation **off** (below) | the determinism and the host isolation Miri's default buys | nothing today: with isolation on the run aborts (below); the two tests would have to stop touching the host first |

**Why the compiler's unit tests run with isolation off** (nightly
1.102.0-nightly of 2026-12-02, miri of 2026-12-02): with isolation on,
`cargo +nightly miri test -p alm --lib` aborts.
`an_output_flag_turns_the_invocation_into_a_build` reaches `Path::is_dir()`
— `src/cli.rs:189`, the `-o` directory check — which this std implements
with a raw `statx` syscall: `unsupported operation: statx not available when
isolation is enabled`. A plain `--lib` and a `--workspace --lib` run hit
the same abort: both include the 77. Miri's own suggested
`MIRIFLAGS=-Zmiri-isolation-error=warn` gets to 76 of 77 and moves the red
to `src/source.rs:154`, where `read_reports_the_path_and_system_error`
asserts `ErrorKind::NotFound` and the isolated `open` answers
`PermissionDenied` (`Operation not permitted`, measured on the same call).
The runtime's 28 tests need neither flag. Both tests are read-only on the
host — one stats `x.so`, the other opens a path that does not exist. What
the flag gives up, per Miri's README, is what isolation buys: a "fully
deterministic execution", and the cut-off from the host's "environment
variables, file systems, and randomness" — which "*not* a proper sandbox"
is the most Miri ever claimed for it. UB detection is not given up: a
deliberate out-of-bounds read is reported as `Undefined Behavior` with the
flag set.

Under Miri `alm-rt` prints three warnings: `unused import: std::ptr` at
`crates/alm-rt/src/rt/exec.rs:5` — under `cfg(miri)` the import's one
`ptr::` use, in `register_now`'s non-Miri twin, is compiled out — and two
`integer-to-pointer cast` advisories at `crates/alm-rt/src/rt/table.rs:476`
and `:548` (`ptr::with_exposed_provenance_mut`, the row-reclaim paths),
where Miri warns it "might miss pointer bugs". A green `--miri` run shows
none of them: the leg is quiet when green, and its second command overwrites
`target/build_err.txt` — run the first command by hand to see them.

The corpus still exercises the runtime heavily — every case runs it, under
the leak gate — but the green line does not: its unit tests run natively
only through the `-p` command above, its Miri interpretation only in the
opt-in `--miri` leg, and its lints only through `--workspace`.

---

## 12. Directory map

| path | tracked | what |
|---|---|---|
| `cases/*.lua` | yes | the corpus |
| `cases/modules/` | yes | the `require` fixtures |
| `run.lua`, `reset.lua`, `conf.lua` | yes | the battery: driver, the relock, the shared functions and the pin grammar |
| `src/` | yes | the compiler library |
| `crates/alm-abi`, `alm-rt`, `alm-driver` | yes | the ABI contract; the runtime + sidecar; the `alm` binary |
| `tests/*.rs`, `tests/common/` | yes | the Rust tests and their shared helpers |
| `tests/census/*.txt` | yes | four frozen census snapshots |
| `tests/goldens/{ast,ir,shape}` | no | the golden dumps — birthed by `ALM_BLESS=1` |
| `lock/`, `lock/.origin` | no | the `.ll` baselines — minted by `reset.lua` |
| `target/` | no | build output, plus the battery's receipts ([§6](#where-the-evidence-is)) |
| `diff/` | no | this run's IR per case |
| `STATUS.md` | no (`*.md`) | the spec line and the open decisions |
| `gauntlet_main.lua` | no | a local benchmark program; no gate reads it |
