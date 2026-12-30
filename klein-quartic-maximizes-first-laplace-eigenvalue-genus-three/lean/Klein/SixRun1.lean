import SixSearch
namespace Klein.Six
set_option maxHeartbeats 0
theorem seed1 : close 5 false [1,2,3,4,5,16, 17, 22] = true := by native_decide
#print axioms seed1
end Klein.Six
