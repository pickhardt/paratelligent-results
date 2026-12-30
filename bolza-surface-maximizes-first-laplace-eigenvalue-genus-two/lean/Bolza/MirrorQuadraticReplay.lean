import MirrorQuadraticCore

namespace Bolza.Mirror.Q
theorem checked : (List.range 4).all verify = true := by native_decide
#print axioms checked
end Bolza.Mirror.Q
