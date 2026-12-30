import JProduct

/-! # Raising a contraction with a holomorphic one-form

The Hermitian contraction removes one index. Its chart expression
contains the factor (1 − |z|²)², whose first derivative at zero vanishes.
The other possible correction is the conjugate of the lowering derivative
of the one-form, which vanishes by holomorphicity.
-/
namespace Bolza.Crossing.DiskOps
open Poincare Poincare.Center Complex Metric Filter Topology
open scoped ContDiff ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 14000

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X}
  {c : Tube.Centered p} {n : ℕ} {f g : X → ℂ}

theorem local_mixed (c : Tube.Centered p) (n : ℕ) (f g : X → ℂ) (x : X) :
    localF c n (f * star g) x =ᶠ[𝓝 (0:ℂ)] fun z =>
      gap z ^ 2 * (localF c (n+1) f x z * conj (localF c 1 g x z)) := by
  filter_upwards [ball_mem_nhds (0:ℂ) one_pos] with z hz
  have s : gap z ^ 2 * deriv (transition c x z) z * conj (deriv (transition c x z) z) = 1 := by
    have m : metricInv z * deriv (transition c x z) z * conj (deriv (transition c x z) z) =
        metricInv 0 := shift_metric hz (unit c x hz)
    rw [metricInv,metricInv,show gap 0 = 1 by simp [gap]] at m
    linear_combination 4 * m
  simp only [localF,Pi.mul_apply,Pi.star_apply,Complex.star_def,pow_one,pow_succ,pow_zero,map_mul,map_one]
  linear_combination -(deriv (transition c x z) z ^ n * f (p x z) * conj (g (p x z))) * s

private theorem mixed_gap : ContDiffAt ℝ ∞ gap 0 :=
  contDiffAt_const.sub (contDiffAt_id.mul conjCLE.contDiff.contDiffAt)

theorem Reg.mixed (hf : Reg c ∞ (n+1) f) (hg : Reg c ∞ 1 g) :
    Reg c ∞ n (f * star g) := by
  intro x
  refine ContDiffAt.congr_of_eventuallyEq ?_ (local_mixed c n f g x)
  exact (mixed_gap.pow 2).mul ((hf x).mul (conjCLE.contDiff.contDiffAt.comp 0 (hg x)))

private theorem hol_conj {G : ℂ → ℂ} (hg : DifferentiableAt ℝ G 0) :
    D (-I) (fun z => conj (G z)) 0 = conj (D I G 0) := by
  change D (-I) (conjCLE ∘ G) 0 = _
  unfold D
  rw [fderiv_comp 0 conjCLE.differentiableAt hg,conjCLE.fderiv]
  change (conj (fderiv ℝ G 0 1) + -I * conj (fderiv ℝ G 0 I)) * (1/2) = _
  simp [map_ofNat]

theorem R_mixed (hf : Reg c ∞ (n+1) f) (hg : Reg c ∞ 1 g) (hl : L c 1 g = 0) :
    R c n (f * star g) = R c (n+1) f * star g := by
  funext x
  have df := (hf.c1 x).differentiableAt le_rfl
  have dg := (hg.c1 x).differentiableAt le_rfl
  have dc : DifferentiableAt ℝ (fun z => conj (localF c 1 g x z)) 0 :=
    conjCLE.differentiableAt.comp 0 dg
  have d := mixed_gap.differentiableAt (by simp)
  have e : D I (localF c 1 g x) 0 = 0 := by
    simpa only [L,Pi.zero_apply,neg_eq_zero] using congrFun hl x
  have h : D (-I) (localF c n (f * star g) x) 0 =
      D (-I) (fun z => gap z ^ 2 * (localF c (n+1) f x z * conj (localF c 1 g x z))) 0 := by
    unfold D
    rw [(local_mixed c n f g x).fderiv_eq]
  rw [R,h]
  simp only [sq]
  rw [D_mul (-I) (d.mul d) (df.mul dc),D_mul (-I) d d,D_mul (-I) df dc,
    hol_conj dg,e,gapHol,origin,origin]
  simp [gap,Complex.star_def,R,mul_comm]

#print axioms Reg.mixed
#print axioms R_mixed
end
end Bolza.Crossing.DiskOps
