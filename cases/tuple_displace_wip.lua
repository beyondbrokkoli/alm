-- EXPECT_PANIC: alm fatal: store through a released row — its housing was already overwritten
-- The latched ghost's housing is displaced mid-tuple and the first
-- store writes through the released row: the runtime dies with the
-- named law. The old XFAIL waited for exactly this landing — the
-- accidental esize abort became a named clean-fatal.
-- The row-displacement gap, kept visible:
-- the first target's obj latches a[0]'s row as a ghost, then the
-- second target's store displaces that row in its cell, and the
-- first store writes through the displaced ghost — the runtime
-- fatals on the released header. The judge prints 0 7 (its GC keeps
-- the old row alive); the dialect's ownership has no story for a
-- latched row whose housing is overwritten mid-tuple, and the checker
-- does not yet reject the composition at compile time — the plain
-- hand-written twin (local r = a[0]; a[0] = {0, 7}; r[1] = 9) dies
-- the same way, its own case now, so the gap predates the sugar.
-- The row-housing lane owes either a compile-time rejection (a store
-- may not displace a row a live ghost aliases) or the named
-- clean-fatal, which is what the runtime answers today; the
-- compile-time rejection stays the larger ownership rule's decision.
local a = { {1, 2}, {3, 4} }
a[0][1], a[0] = 9, {0, 7}
print(a[0][0], a[0][1])
