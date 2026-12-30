import RegCompare

/-! # Exact computation of the finite check
This is the single native decision in the new register argument. -/
namespace Bolza.Cert
set_option maxRecDepth 80000
set_option maxHeartbeats 5000000
theorem verified : verify = true := by native_decide
#print axioms verified
end Bolza.Cert
