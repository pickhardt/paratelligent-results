import Signs
namespace Signs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def Cubic : List ℤ := [
  73198795619294136187354634047941,
  220610559670910812590617190000000,
  221625425279301340700000000000000,
  74213654157000000000000000000000]

theorem Cubic_sign : Good Cubic := by
  apply sound 0
  decide +kernel
#print axioms Cubic_sign
end Signs
