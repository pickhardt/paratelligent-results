import SixSearch
namespace Klein.Six
set_option maxHeartbeats 0
theorem quad4 : close 4 false [1, 2, 3, 4, 8, 10, 13] = true := by native_decide
#print axioms quad4
end Klein.Six
