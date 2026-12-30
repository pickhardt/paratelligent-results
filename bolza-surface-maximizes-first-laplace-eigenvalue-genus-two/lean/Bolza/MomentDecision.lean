import MomentQCheck

/-! # Finite decision for the ten derivative and six Beltrami coordinates -/
namespace Bolza.Cert
set_option maxRecDepth 90000
set_option maxHeartbeats 6000000
theorem allVerified : (gradientTest && muTest) = true := by native_decide
#print axioms allVerified
end Bolza.Cert
