import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! # The local residual of a glued quadratic differential

Use a centered disk with metric 4 |dz|² / (1 - |z|²)². Write each
quadratic coefficient as 4 F. At the origin its metric size is ‖F 0‖.
The metric size of its lowering derivative there is the norm of
(∂ₓF + i ∂ᵧF) / 4. Only the two neighboring cutoffs contribute
to this derivative. The primary cutoff is locally constant and equal
to one. A missing neighbor can be represented by the zero cutoff
and a copy of the primary polynomial. -/

namespace Bolza.Quasi.Weight
open Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 13000

def lower (F : ℂ → ℂ) : ℂ :=
  (fderiv ℝ F 0 1 + Complex.I * fderiv ℝ F 0 Complex.I) / 4

def lift (a : ℂ → ℝ) : ℂ → ℂ := fun z => a z

/-- At the disk origin the hyperbolic slope bound 16 becomes 32
in Euclidean coordinates. -/
structure Cut (a : ℂ → ℝ) : Prop where
  nonneg : 0 ≤ a 0
  diff : DifferentiableAt ℝ a 0
  slope : ‖(⟨fderiv ℝ a 0 1, fderiv ℝ a 0 Complex.I⟩ : ℂ)‖ ≤ 32

def den (a b : ℂ → ℝ) (z : ℂ) := 1 + (lift a z + lift b z)
def num (P U V : ℂ → ℂ) (a b : ℂ → ℝ) (z : ℂ) :=
  P z + (lift a z * U z + lift b z * V z)
def blend (P U V : ℂ → ℂ) (a b : ℂ → ℝ) (z : ℂ) :=
  num P U V a b z / den a b z

/-- The two discrepancies are evaluated in the same centered frame. -/
structure Overlap (P U V : ℂ → ℂ) (a b : ℂ → ℝ) : Prop where
  first : Cut a
  second : Cut b
  hp : DifferentiableAt ℂ P 0
  hu : DifferentiableAt ℂ U 0
  hv : DifferentiableAt ℂ V 0
  du : ‖U 0 - P 0‖ ≤ 0.00000000001
  dv : ‖V 0 - P 0‖ ≤ 0.00000000001

def Patch (raw glue residual : ℂ) : Prop :=
  ∃ P U V a b, Overlap P U V a b ∧ raw = star (P 0) ∧
    glue = star (blend P U V a b 0) ∧ residual = lower (blend P U V a b)

variable {P U V : ℂ → ℂ} {a b : ℂ → ℝ}

private theorem lower_add (p : DifferentiableAt ℝ P 0) (u : DifferentiableAt ℝ U 0) :
    lower (fun z => P z + U z) = lower P + lower U := by
  unfold lower
  rw [fderiv_add p u]
  simp only [ContinuousLinearMap.add_apply]
  ring

private theorem lower_mul (p : DifferentiableAt ℝ P 0) (u : DifferentiableAt ℝ U 0) :
    lower (fun z => P z * U z) = P 0 * lower U + U 0 * lower P := by
  unfold lower
  rw [fderiv_mul p u]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem lower_holomorphic (p : DifferentiableAt ℂ P 0) : lower P = 0 := by
  rw [lower,(p.hasFDerivAt.restrictScalars ℝ).fderiv]
  let L := fderiv ℂ P 0
  change (L 1 + Complex.I * L Complex.I) / 4 = 0
  have e : L Complex.I = Complex.I * L 1 := by
    simpa only [smul_eq_mul, mul_one] using L.map_smul Complex.I (1:ℂ)
  rw [e,← mul_assoc,Complex.I_mul_I,neg_one_mul,add_neg_cancel,zero_div]

theorem Cut.lift_diff (h : Cut a) : DifferentiableAt ℝ (lift a) 0 :=
  (Complex.ofRealCLM.hasFDerivAt.comp (0:ℂ) h.diff.hasFDerivAt).differentiableAt

theorem Cut.lower_bound (h : Cut a) : ‖lower (lift a)‖ ≤ 8 := by
  have d : HasFDerivAt (lift a) (Complex.ofRealCLM.comp (fderiv ℝ a 0)) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp (0:ℂ) h.diff.hasFDerivAt
  rw [lower,d.fderiv]
  change ‖((fderiv ℝ a 0 1 : ℂ) + Complex.I * (fderiv ℝ a 0 Complex.I : ℂ)) / 4‖ ≤ 8
  have form (x y : ℝ) : (x:ℂ) + Complex.I * (y:ℂ) = ⟨x,y⟩ := by
    apply Complex.ext <;> simp
  rw [form,norm_div]
  norm_num
  linarith only [h.slope]

namespace Overlap
variable (h : Overlap P U V a b)

include h in
theorem den_norm : ‖den a b 0‖ = 1 + (a 0 + b 0) := by
  have e : den a b 0 = ((1 + (a 0 + b 0) : ℝ) : ℂ) := by simp [den,lift]
  rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
  linarith only [h.first.nonneg,h.second.nonneg]

include h in
theorem den_one : 1 ≤ ‖den a b 0‖ := by
  rw [h.den_norm]
  exact le_add_of_nonneg_right (add_nonneg h.first.nonneg h.second.nonneg)

include h in
theorem den_ne : den a b 0 ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one h.den_one)

include h in
theorem value : ‖blend P U V a b 0 - P 0‖ ≤ 0.00000000001 := by
  have e : den a b 0 * (blend P U V a b 0 - P 0) =
      lift a 0 * (U 0 - P 0) + lift b 0 * (V 0 - P 0) := by
    rw [mul_sub,blend,mul_div_cancel₀ _ h.den_ne]
    unfold den num
    ring
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h.den_ne)
  rw [← norm_mul,e]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,h.den_norm,lift,lift,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h.first.nonneg,abs_of_nonneg h.second.nonneg]
  linarith only [mul_le_mul_of_nonneg_left h.du h.first.nonneg,
    mul_le_mul_of_nonneg_left h.dv h.second.nonneg]

include h in
theorem lower_identity :
    den a b 0 * lower (blend P U V a b) =
      (U 0 - blend P U V a b 0) * lower (lift a) +
      (V 0 - blend P U V a b 0) * lower (lift b) := by
  have p := h.hp.restrictScalars ℝ
  have u := h.hu.restrictScalars ℝ
  have v := h.hv.restrictScalars ℝ
  have x := h.first.lift_diff
  have y := h.second.lift_diff
  have d : DifferentiableAt ℝ (den a b) 0 :=
    (differentiableAt_const 1).add (x.add y)
  have n : DifferentiableAt ℝ (num P U V a b) 0 :=
    p.add ((x.mul u).add (y.mul v))
  have f : DifferentiableAt ℝ (blend P U V a b) 0 := by
    unfold blend
    simp only [div_eq_mul_inv]
    exact n.mul (d.inv h.den_ne)
  have e : (fun z => den a b z * blend P U V a b z) =ᶠ[𝓝 0] num P U V a b := by
    filter_upwards [d.continuousAt.eventually_ne h.den_ne] with z hz
    exact mul_div_cancel₀ _ hz
  have eq : lower (fun z => den a b z * blend P U V a b z) = lower (num P U V a b) := by
    unfold lower
    rw [e.fderiv_eq]
  have dl : lower (den a b) = lower (lift a) + lower (lift b) := by
    unfold den lower
    rw [fderiv_const_add,fderiv_add x y]
    simp only [ContinuousLinearMap.add_apply]
    ring
  rw [lower_mul d f,dl] at eq
  unfold num at eq
  rw [lower_add p ((x.mul u).add (y.mul v)),lower_add (x.mul u) (y.mul v),
    lower_mul x u,lower_mul y v,lower_holomorphic h.hp,lower_holomorphic h.hu,
    lower_holomorphic h.hv] at eq
  rw [eq_sub_of_add_eq eq]
  ring

include h in
theorem residual : ‖lower (blend P U V a b)‖ ≤ 32 * 0.00000000001 := by
  let W := blend P U V a b 0
  have err (x : ℂ) (e : ‖x - P 0‖ ≤ 0.00000000001) (c : ℂ) (k : ‖c‖ ≤ 8) :
      ‖(x - W) * c‖ ≤ (2*0.00000000001)*8 := by
    rw [norm_mul]
    apply mul_le_mul _ k (norm_nonneg _) (by norm_num)
    have d := dist_triangle x (P 0) W
    simp only [dist_eq_norm] at d
    rw [norm_sub_rev (P 0) W] at d
    have r : ‖W - P 0‖ ≤ 0.00000000001 := h.value
    linarith only [e,d,r]
  refine (le_mul_of_one_le_left (norm_nonneg _) h.den_one).trans ?_
  rw [← norm_mul,h.lower_identity]
  apply (norm_add_le _ _).trans
  exact (add_le_add (err _ h.du _ h.first.lower_bound)
    (err _ h.dv _ h.second.lower_bound)).trans (by norm_num)

end Overlap

theorem Patch.sharp {raw glue residual : ℂ} (h : Patch raw glue residual) :
    ‖residual‖ ≤ 32 * 0.00000000001 := by
  obtain ⟨P,U,V,a,b,h,_,_,rfl⟩ := h
  exact h.residual

theorem Patch.bounds {raw glue residual : ℂ} (h : Patch raw glue residual) :
    ‖glue - raw‖ ≤ 0.00000000001 ∧ ‖residual‖ ≤ 50 * 0.00000000001 := by
  obtain ⟨P,U,V,a,b,h,rfl,rfl,rfl⟩ := h
  rw [← star_sub,norm_star]
  exact ⟨h.value,h.residual.trans (by norm_num)⟩

#print axioms lower_holomorphic
#print axioms Overlap.value
#print axioms Overlap.lower_identity
#print axioms Overlap.residual
#print axioms Patch.sharp
#print axioms Patch.bounds
end
end Bolza.Quasi.Weight
