import PLaPrimitive
import CentralResidue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Linearity in the first slot of the local residue formula

It suffices to identify the first differential on the unramified affine
locus. The punctured neighborhood of any local parameter at infinity
maps into this locus. The two monic extensions then supply an analytic
extension of the given differential and determine all its coefficients.
-/
namespace Bolza.Geo.InfinityChart
open PC.Bilinear Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 11000

variable {P : ℂ → ℂ × ℂ} {Q : ℂ × ℂ → ℂ} {f g : Diff}

theorem LocalParameter.ordinary (h : LocalParameter P Q) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), affineY P t ^ 2 = PeriodSym.Curve.P (affineX P t) ∧
      affineY P t ≠ 0 := by
  have origin : Q (0,0) = 0 := by simpa only [h.center] using h.left.self_of_nhds
  have avoid : ∀ᶠ t in 𝓝 (0:ℂ), (P t).1^4 ≠ 1 :=
    (h.analytic.continuousAt.fst.pow 4).eventually_ne (by simp [h.center])
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h.left,
    eventually_nhdsWithin_of_eventually_nhds h.equation,
    eventually_nhdsWithin_of_eventually_nhds avoid,self_mem_nhdsWithin] with t ht eq hn nt
  have hu : (P t).1 ≠ 0 := by
    intro hz
    have hv : (P t).2 = 0 := sq_eq_zero_iff.mp (by simp [eq,hz])
    exact nt (ht.symm.trans ((congrArg Q (Prod.ext hz hv)).trans origin))
  have hv : (P t).2 ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : (2:ℕ) ≠ 0),pow_succ] at eq
    exact hn (mul_right_cancel₀ hu ((sub_eq_zero.mp eq.symm).symm.trans (one_mul _).symm))
  refine ⟨?_,div_ne_zero hv (pow_ne_zero _ hu)⟩
  rw [affineY,affineX,div_pow,eq,PeriodSym.Curve.P]
  field_simp
  ring_nf
  simp

theorem LocalParameter.linear_pullback (h : LocalParameter P Q) (c d : ℂ)
    (span : ∀ x y : ℂ, y^2 = PeriodSym.Curve.P x → y ≠ 0 → f x y = (c+d*x)/y) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), differential P f t =
      c * differential P (monic 0) t + d * differential P (monic 1) t := by
  filter_upwards [h.ordinary] with t ht
  simp only [differential,span _ _ ht.1 ht.2,monic,pow_zero,pow_one]
  ring

theorem Series.linear_coeff (a : Series P f) (h : LocalParameter P Q)
    (a₀ : Series P (monic 0)) (a₁ : Series P (monic 1)) (c d : ℂ)
    (span : ∀ x y : ℂ, y^2 = PeriodSym.Curve.P x → y ≠ 0 → f x y = (c+d*x)/y)
    (n : ℕ) : a.coeff n = c * a₀.coeff n + d * a₁.coeff n := by
  obtain ⟨F,hF,eF⟩ := h.monic_extension 0
  obtain ⟨G,hG,eG⟩ := h.monic_extension 1
  let U := (fun z => c * F z) + (fun z => d * G z)
  have eu : U =ᶠ[𝓝[≠] (0:ℂ)] differential P f := by
    filter_upwards [h.linear_pullback c d span,eF,eG] with t ht h₀ h₁
    change c * F t + d * G t = _
    rw [h₀,h₁,ht]
    rfl
  have h₀ : AnalyticAt ℂ (fun z => c * F z) 0 := analyticAt_const.mul hF
  have h₁ : AnalyticAt ℂ (fun z => d * G z) 0 := analyticAt_const.mul hG
  have hu : AnalyticAt ℂ U 0 := h₀.add h₁
  rw [← a.taylor_coeff hu eu n, ← a₀.taylor_coeff hF eF n, ← a₁.taylor_coeff hG eG n]
  unfold U
  rw [iteratedDeriv_add h₀.contDiffAt h₁.contDiffAt,
      iteratedDeriv_const_mul hF.contDiffAt c,iteratedDeriv_const_mul hG.contDiffAt d]
  ring

theorem Series.linear_residue (a : Series P f) (h : LocalParameter P Q)
    (a₀ : Series P (monic 0)) (a₁ : Series P (monic 1)) (c d : ℂ)
    (span : ∀ x y : ℂ, y^2 = PeriodSym.Curve.P x → y ≠ 0 → f x y = (c+d*x)/y)
    (b : Series P g) :
    a.finiteResidue b = c * a₀.finiteResidue b + d * a₁.finiteResidue b := by
  unfold finiteResidue
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have e := a.linear_coeff h a₀ a₁ c d span k.toNat
  rw [Int.toNat_of_nonneg (Finset.mem_Icc.mp hk).1] at e
  rw [e]
  ring

#print axioms LocalParameter.ordinary
#print axioms LocalParameter.linear_pullback
#print axioms Series.linear_coeff
#print axioms Series.linear_residue
end
end Bolza.Geo.InfinityChart
