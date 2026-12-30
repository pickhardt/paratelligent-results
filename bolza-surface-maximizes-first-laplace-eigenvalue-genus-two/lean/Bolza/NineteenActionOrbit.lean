import NineteenActionTile
import NineteenTilesAE

/-! # Transport from the base tile along the symmetry orbit -/
namespace Bolza.Quasi.Mirrors
open MeasureTheory Lens
noncomputable section
set_option maxHeartbeats 2500000
attribute [local instance] Model.meas Model.finite Model.normed Model.ips
variable {m : Model} {d : ℕ} {P Q : ℝ}
    {p : Fin d → Lp ℝ 2 m.μ} {M : Mat d} {code : ℝ → ℝ → Fin d → ℝ}

theorem orbit (g : TriangleCover m P Q) (a : Frame m.μ) (words : Words g.tiles a)
    (h : Law a p M) (base : Base g.tiles p code) : Orbit g.tiles p M code :=
  fromBase a (fun e => g.ae 0 e) words h base

#print axioms orbit
end
end Bolza.Quasi.Mirrors
