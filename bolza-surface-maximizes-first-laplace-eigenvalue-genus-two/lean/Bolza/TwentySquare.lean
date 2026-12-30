import TwentySquareBase
import IntegralBounds

/-! # Specialization to the three certified densities

This is the only use of the earlier numerical regularity certificate
in the proof of square integrability. -/

namespace Bolza.Quasi.Mirrors
open MeasureTheory Lens
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
attribute [local instance] Model.meas Model.finite
variable {m : Model} {g : TriangleCover m Triangle.P Triangle.Q}

private theorem den_meas (j : ℕ) : Measurable (fun z : Triangle.Plane => Cub.trial.density j z.1 z.2) :=
  Cub.Trace.reg_measurable (Cub.trial.out[j]?.getD 0)

private theorem analytic (j : ℕ) (hj : j < 11) :
    Gauss.AnalyticSquare (Cub.trial.density j) :=
  Cub.trial.analytic j (List.all_eq_true.mp Cub.regular j (List.mem_range.mpr hj))

theorem Painted.squareT {u : Fin 3 → m.X → ℝ} (a : Painted g T Cub.Trace.T u)
    (meas : ∀ i, Measurable (u i)) : ∀ i, MemLp (u i) 2 m.μ :=
  a.square meas orthT (den_meas 0) Cub.Trace.densityT (analytic 0 (by decide))

theorem Painted.squareU {u : Fin 4 → m.X → ℝ} (a : Painted g U Cub.Trace.U u)
    (meas : ∀ i, Measurable (u i)) : ∀ i, MemLp (u i) 2 m.μ :=
  a.square meas orthU (den_meas 2) Cub.Trace.densityU (analytic 2 (by decide))

theorem Painted.squareE {u : Fin 2 → m.X → ℝ} (a : Painted g E Cub.Trace.E u)
    (meas : ∀ i, Measurable (u i)) : ∀ i, MemLp (u i) 2 m.μ :=
  a.square meas orthE (den_meas 3) Cub.Trace.densityE (analytic 3 (by decide))

#print axioms Painted.squareT
#print axioms Painted.squareU
#print axioms Painted.squareE
end
end Bolza.Quasi.Mirrors
