-- EXPECT_PANIC: alm fatal: store through a released row — its housing was already overwritten
-- The plain twin of tuple_displace_wip's sugar, hand-written: the
-- local latches a[0]'s row, the next store displaces that row in its
-- cell, and the last store writes through the released row — the
-- runtime dies with the named law, the same death the sugar case
-- answers. The checker does not yet reject the composition at
-- compile time; the row-housing lane owes either that rejection or
-- this law, and today the law is what holds it.
local a = { {1, 2}, {3, 4} }
local r = a[0]
a[0] = {0, 7}
r[1] = 9
