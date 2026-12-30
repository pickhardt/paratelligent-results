import KDensityCore
namespace Klein.KDensity

theorem value_ok : passes 0 1489 = true := by native_decide
theorem plus_ok : passes 1 733000 = true := by native_decide
theorem minus_ok : passes (-1) 733000 = true := by native_decide

#print axioms value_ok
#print axioms plus_ok
#print axioms minus_ok
end Klein.KDensity
