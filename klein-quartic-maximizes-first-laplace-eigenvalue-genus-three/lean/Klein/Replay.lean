import Census
namespace Klein.Search
set_option maxHeartbeats 0
theorem first : included false g1 = true := by native_decide
theorem second : included false g2 = true := by native_decide
theorem third : included true g3 = true := by native_decide
theorem fourth : included true g4 = true := by native_decide
#print axioms first
end Klein.Search
