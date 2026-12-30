import SixSearch
namespace Klein.Six
set_option maxHeartbeats 0
theorem seed0 : close 5 false [1,2,3,4,5,8, 10, 12] = true := by native_decide
#print axioms seed0
end Klein.Six
