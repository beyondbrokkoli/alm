-- EXPECT: 1
-- EXPECT_LUA54: 0
local t = {1}
local u = t
t = nil
print(u[0])
