import HTCore
namespace Klein.Spline
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 60000
theorem rows_ok : (List.range 15).all checkRow = true := by decide +kernel
#print axioms rows_ok
end Klein.Spline
