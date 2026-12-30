import KChain

/-! # Curvature via the principal derivative of the forward map

Multiplying the principal derivative by the square of the disk factor
cancels the connection term from the Codazzi equation. Pulling this
product back by the inverse map leaves one antiholomorphic derivative
whose coefficient vanishes at the center.
-/
namespace Bolza.Quasi.Surface.Curv
open Poincare Complex Filter Topology Crossing.DiskOps
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000

variable {F H b : ℂ → ℂ} {w : ℂ}

private def weighted (F : ℂ → ℂ) (z : ℂ) := D (-I) F z * gap z ^ 2

def flux (F H : ℂ → ℂ) (w : ℂ) := D (-I) F (H w) * gap (H w) ^ 2

private theorem gap_smooth (z : ℂ) : ContDiffAt ℝ 2 gap z :=
  contDiffAt_const.sub (contDiffAt_id.mul conjCLE.contDiff.contDiffAt)

theorem flux_smooth (h0 : H 0 = 0) (hf : ContDiffAt ℝ 3 F 0) (hh : ContDiffAt ℝ 2 H 0) :
    ContDiffAt ℝ 2 (flux F H) 0 := by
  have k := hf.fderiv_right (m:=2) (by norm_num)
  have l : ContDiffAt ℝ 2 (D (-I) F) 0 :=
    ((k.clm_apply contDiffAt_const).add
      (contDiffAt_const.mul (k.clm_apply contDiffAt_const))).mul contDiffAt_const
  refine (show ContDiffAt ℝ 2 (weighted F) (H 0) from ?_).comp 0 hh
  rw [h0]
  exact l.mul ((gap_smooth _).pow 2)

private theorem weighted_d (hf : ContDiffAt ℝ 2 F w) :
    DifferentiableAt ℝ (weighted F) w :=
  (D_diff _ hf).mul (((gap_smooth w).differentiableAt (by norm_num)).pow 2)

private theorem weighted_bar (hf : ContDiffAt ℝ 2 F w) (hw : gap w ≠ 0)
    (bel : D I F =ᶠ[𝓝 w] fun z => D (-I) F z * b z)
    (cod : DifferentiableAt ℝ b w ∧ D (-I) b w = -connection w * b w) :
    D I (weighted F) w = b w * D (-I) (weighted F) w +
       (-(2:ℂ) * w / gap w) * weighted F w := by
  have g := (gap_smooth w).differentiableAt (by norm_num)
  have a := D_diff (-I) hf
  have e : D I (D (-I) F) w =
      D (-I) F w * (-connection w * b w) + b w * D (-I) (D (-I) F) w := by
    rw [D_commute I (-I) hf, D_at (-I) bel, D_mul (-I) a cod.1, cod.2]
  unfold weighted
  simp only [pow_two]
  rw [D_mul I a (g.mul g),D_mul (-I) a (g.mul g),D_mul I g g,D_mul (-I) g g,
    gapBar,gapHol,e,connection]
  field_simp
  ring

theorem inverse_bel (hf : DifferentiableAt ℝ F (H w)) (hh : DifferentiableAt ℝ H w)
    (inv : F ∘ H =ᶠ[𝓝 w] id) (bel : D I F (H w) = D (-I) F (H w) * b (H w)) :
    D I H w + b (H w) * conj (D (-I) H w) = 0 := by
  have t : D (-I) F (H w) * (D (-I) H w + b (H w) * conj (D I H w)) = 1 := by
    rw [mul_add,← mul_assoc,← bel,← chain_z hf hh,D_at _ inv]
    change D (-I) (fun z => z) w = _
    rw [D_id,neg_mul,I_mul_I]
    norm_num
  have q : D (-I) F (H w) ≠ 0 := left_ne_zero_of_mul (t.trans_ne one_ne_zero)
  apply mul_left_cancel₀ q
  rw [mul_zero,mul_add,← mul_assoc,← bel,← chain_bar_z hf hh,D_at _ inv]
  change D I (fun z => z) w = _
  rw [D_id,I_mul_I]
  norm_num

theorem flux_bar (h0 : H 0 = 0) (hf : ContDiffAt ℝ 3 F 0) (hh : ContDiffAt ℝ 2 H 0)
    (inv : F ∘ H =ᶠ[𝓝 0] id)
    (bel : D I F =ᶠ[𝓝 0] fun z => D (-I) F z * b z)
    (cod : ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℝ b z ∧ D (-I) b z = -connection z * b z) :
    D I (flux F H) =ᶠ[𝓝 0] fun w =>
      flux F H w * (-(2:ℂ) * H w / gap (H w) * conj (D (-I) H w)) := by
  have t : Tendsto H (𝓝 0) (𝓝 0) := by simpa only [h0] using hh.continuousAt.tendsto
  have g : ∀ᶠ z in 𝓝 (0:ℂ), gap z ≠ 0 := (gap_smooth 0).continuousAt.eventually_ne (by simp [gap])
  filter_upwards [t.eventually g,t.eventually cod,t.eventually bel.eventually_nhds,
    inv.eventually_nhds,t.eventually (hf.eventually (by norm_num)),hh.eventually (by norm_num)]
    with w gw cw bw iw fw hw
  have a := hw.differentiableAt (by norm_num)
  have f : ContDiffAt ℝ 2 F (H w) := fw.of_le (by rw [show (3:WithTop ℕ∞) = 2+1 by norm_num]; exact le_self_add)
  have q := inverse_bel (f.differentiableAt (by norm_num)) a iw bw.self_of_nhds
  change D I (weighted F ∘ H) w = weighted F (H w) * _
  rw [chain_bar_z (weighted_d f) a, weighted_bar f gw bw cw]
  linear_combination D (-I) (weighted F) (H w) * q

#print axioms flux_smooth
#print axioms inverse_bel
#print axioms flux_bar
end
end Bolza.Quasi.Surface.Curv
