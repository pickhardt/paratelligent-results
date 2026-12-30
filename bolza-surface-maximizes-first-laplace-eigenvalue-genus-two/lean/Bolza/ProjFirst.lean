import ProjFirstEnergy
import NineteenDeform

/-! # Gradients of normalized first spectral projections

The scalar trial used in the comparison is a normalized projection
of a smooth glued function. Choose a finite spectral representative
and take its actual gradient. Green's identity turns the projection
estimate into a bound on the gradient difference with no loss. -/
namespace Bolza.Quasi.Surface.Realization
open MeasureTheory Radial Deformation
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 18000
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} (q : Realization ν p charts)
    (centered : Tube.Centered p) (iso : Isometric p q.orbit.mirrors) (i : Fin 3)

theorem firstRep_exists :
    ∃ φ : X → ℝ, ((q.scalar centered iso i).field : X → ℝ) =ᵐ[area ν] φ ∧
      C2 p φ ∧ ∀ x, lap p φ x = q.res.lam 0 * φ x :=
  q.res.represent (q.cluster centered).some _ (q.support centered iso i)

def firstRep : X → ℝ := (q.firstRep_exists centered iso i).choose

theorem firstRep_ae :
    ((q.scalar centered iso i).field : X → ℝ) =ᵐ[area ν] q.firstRep centered iso i :=
  (q.firstRep_exists centered iso i).choose_spec.1

theorem firstRep_smooth : C2 p (q.firstRep centered iso i) :=
  (q.firstRep_exists centered iso i).choose_spec.2.1

theorem firstRep_lap (x : X) :
    lap p (q.firstRep centered iso i) x = q.res.lam 0 * q.firstRep centered iso i x :=
  (q.firstRep_exists centered iso i).choose_spec.2.2 x

theorem first_energy :
    (∫ x, ‖grad p (q.firstRep centered iso i) x -
      ‖q.trials.t.function q.res i‖⁻¹ • grad p (q.trials.t.f i) x‖^2 ∂area ν) ≤
        4*projectionRadius^4 + 6*projectionRadius^2 := by
  have hr : (q.trials.t.residual q.res i : X → ℝ) =ᵐ[area ν]
      fun x => lap p (q.trials.t.f i) x - center * q.trials.t.f i x := by
    have e : eigen Family.T.idx = center := by norm_num [eigen,Family.idx,lT,scaleL,center]
    rw [← e]
    exact q.trials.t.residual_ae q.res i
  rw [difference_energy q.res.calculus (q.firstRep_smooth centered iso i)
    (q.trials.t.smooth i) (q.firstRep_lap centered iso i) (q.firstRep_ae centered iso i)
    (q.trials.t.function_ae q.res i) hr]
  have h := (q.multiplicity centered iso).1
  let v := q.input centered
  exact ((q.cluster centered).some.first_column
    ⟨(h 1).mpr (by decide),(h 2).mpr (by decide)⟩ v.symmetry.t.T v.aT.scalar
    v.lowerT i).2.2.2.2.2

variable (hm : AEStronglyMeasurable (fun x => star (grad p (q.firstRep centered iso i) x)) (area ν))

include hm in
theorem projectedGradient_mem :
    MemLp (fun x => star (grad p (q.firstRep centered iso i) x)) 2 (area ν) := by
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  simp only [norm_star]
  exact continuous_int (q.res.calculus.intrinsic _ (q.firstRep_smooth centered iso i)).2.1

def projectedGradient : Lp ℂ 2 (area ν) :=
  (q.projectedGradient_mem centered iso i hm).toLp _

theorem projectedGradient_ae :
    (q.projectedGradient centered iso i hm : X → ℂ) =ᵐ[area ν]
      fun x => star (grad p (q.firstRep centered iso i) x) :=
  MemLp.coeFn_toLp _

theorem projectedGradient_inner (j : Fin 3)
    (hj : AEStronglyMeasurable (fun x => star (grad p (q.firstRep centered iso j) x)) (area ν)) :
    ⟪q.projectedGradient centered iso i hm,q.projectedGradient centered iso j hj⟫_ℝ =
      q.res.lam 0 * ⟪(q.scalar centered iso i).field,(q.scalar centered iso j).field⟫_ℝ :=
  starred_pair q.res.calculus (q.firstRep_smooth centered iso i) (q.firstRep_smooth centered iso j)
    (q.firstRep_lap centered iso j) (q.firstRep_ae centered iso i) (q.firstRep_ae centered iso j)
    (q.projectedGradient_ae centered iso i hm) (q.projectedGradient_ae centered iso j hj)

theorem projectedGradient_norm_sq :
    ‖q.projectedGradient centered iso i hm‖^2 = q.res.lam 0 := by
  rw [← real_inner_self_eq_norm_sq,q.projectedGradient_inner centered iso i hm i hm,
    real_inner_self_eq_norm_sq,q.norm_one centered iso i,one_pow,mul_one]

theorem projection_bound (U : Lp ℂ 2 (area ν))
    (u : (U : X → ℂ) =ᵐ[area ν] fun x =>
      ‖q.trials.t.function q.res i‖⁻¹ • star (grad p (q.trials.t.f i) x)) :
    ‖q.projectedGradient centered iso i hm - U‖ ≤
      Real.sqrt (4*projectionRadius^4 + 6*projectionRadius^2) := by
  apply Real.le_sqrt_of_sq_le
  rw [starred_distance _ _ _ (q.projectedGradient_ae centered iso i hm) u]
  exact q.first_energy centered iso i

theorem first_close (G U : Lp ℂ 2 (area ν))
    (u : (U : X → ℂ) =ᵐ[area ν] fun x =>
      ‖q.trials.t.function q.res i‖⁻¹ • star (grad p (q.trials.t.f i) x))
    (h : ‖U-G‖ ≤ allowance.e) :
    ‖q.projectedGradient centered iso i hm - G‖ ≤ allowance.f := by
  have t := dist_triangle (q.projectedGradient centered iso i hm) U G
  simp only [dist_eq_norm] at t
  apply t.trans
  rw [add_comm]
  exact add_le_add h (q.projection_bound centered iso i hm U u)

/-- The exact loss retained by the comparison is below three quarters of a
millionth in the gradient norm. -/
theorem allowance_upper : allowance.f ≤ 0.00000075 := by
  let r := Real.sqrt (4*Real.pi)
  have hi : r ≤ 3.55 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith only [Real.pi_lt_d2]⟩
  have pos : 0 < 0.39 - r * 0.00000000001 := by linarith only [hi]
  have glue :
      (r * (100*0.00000000001+0.0000000006) + 3*(r*0.00000000001)) /
        (0.39 - r*0.00000000001) ≤ 0.0000000149 := by
    rw [div_le_iff₀ pos]
    linarith only [hi]
  have spec : Real.sqrt (4*projectionRadius^4+6*projectionRadius^2) ≤ 0.000000735 := by
    rw [Real.sqrt_le_iff]
    norm_num [projectionRadius]
  exact (add_le_add glue spec).trans (by norm_num)

theorem first_close_numeric (G U : Lp ℂ 2 (area ν))
    (u : (U : X → ℂ) =ᵐ[area ν] fun x =>
      ‖q.trials.t.function q.res i‖⁻¹ • star (grad p (q.trials.t.f i) x))
    (h : ‖U-G‖ ≤ allowance.e) :
    ‖q.projectedGradient centered iso i hm - G‖ ≤ 0.00000075 :=
  (q.first_close centered iso i hm G U u h).trans allowance_upper

#print axioms firstRep
#print axioms first_energy
#print axioms projectedGradient
#print axioms projectedGradient_inner
#print axioms projectedGradient_norm_sq
#print axioms first_close
#print axioms first_close_numeric
end
end Bolza.Quasi.Surface.Realization
