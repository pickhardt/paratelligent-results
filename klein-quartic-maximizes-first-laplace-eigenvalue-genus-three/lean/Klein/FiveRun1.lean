import SixSearch
namespace Klein.Six
set_option maxHeartbeats 0
theorem quad1 : close 4 false [1, 2, 4, 7, 8, 11, 14] = true := by native_decide
#print axioms quad1
end Klein.Six
