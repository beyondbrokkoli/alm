-- EXPECT: 8
-- XFAIL: the pre-header
-- materializes the reserve from the raw bound, so an unfillable
-- bound aborts before the first store; the judge allocates lazily
-- and prints 8. Flip when reserves stop materializing eagerly from
-- the bound.
-- The no-offset sibling: the reserve is the raw bound, and a
-- maxinteger bound is unallocatable — the allocator's checked layout
-- math aborts loudly. Pinning the current law: pre-header
-- over-reporting on an unfillable bound dies diagnosed (the extreme
-- data point for the zero-trip reserve decision).
local function fill()
  local t = {}
  local i = 0
  while i < 9223372036854775807 do
    t[i] = i
    i = i + 1
    if i > 8 then return t end
  end
end
local t = fill()
print(#t)
