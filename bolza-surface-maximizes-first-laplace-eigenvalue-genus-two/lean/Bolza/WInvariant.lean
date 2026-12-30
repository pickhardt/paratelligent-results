import WWeighted

/-! # Isotropy against an invariant signed test function

For a nonnegative test multiply the three columns by its square root.
This preserves the transformation law and requires no change of measure.
Subtract the positive and negative parts for a general real test. -/
namespace Bolza.Quasi.Surface
open MeasureTheory Moment Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 19000

namespace Energy
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {f : Fin 3 → X ≃ᵐ X} (r : Fin 3 → Lp ℂ ⊤ μ)
    (mp : ∀ i, MeasurePreserving (f i) μ μ)
    (wr : Weight.Law μ f (fun j x => r j x)) (d : Fin 3 → ℂ)

include mp wr in
theorem test_nonneg (P : X → ℝ) (hc : Continuous P) (hn : ∀ x, 0 ≤ P x)
    (inv : ∀ i, ∀ᵐ x ∂μ, P (f i x) = P x) :
    Integrable (fun x => P x * ‖∑ i, d i * r i x‖^2) μ ∧
    Integrable (fun x => P x * avg (fun i => ‖r i x‖^2)) μ ∧
    (∫ x, P x * ‖∑ i, d i * r i x‖^2 ∂μ) =
      (∑ i, ‖d i‖^2) * ∫ x, P x * avg (fun i => ‖r i x‖^2) ∂μ := by
  let z (i : Fin 3) (x : X) := (Real.sqrt (P x) : ℂ) * r i x
  have law : Weight.Law μ f z := by
    intro i
    filter_upwards [inv i,wr i] with x h e
    obtain ⟨a,ha,b⟩ := e
    refine ⟨a,ha,?_⟩
    intro j
    rw [show z j (f i x) = (Real.sqrt (P (f i x)):ℂ)*r j (f i x) from rfl,h,b j,mul_left_comm]
    fin_cases i <;> fin_cases j <;> simp [Weight.move,Weight.axes,z]
  have m : MemLp (fun x => (Real.sqrt (P x) : ℂ)) 2 μ := by
    have c := Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hc)
    exact (memLp_two_iff_integrable_sq_norm c.aestronglyMeasurable).mpr
      ((c.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  have zi (i : Fin 3) : MemLp (z i) 2 μ := (Lp.memLp (r i)).mul' m
  have di (i : Fin 3) := (zi i).const_mul (d i)
  have m' : MemLp (fun x => ∑ i, d i * z i x) 2 μ := by
    simp only [Fin.sum_univ_three]
    exact ((di 0).add (di 1)).add (di 2)
  have e (x : X) : P x * ‖∑ i, d i * r i x‖^2 = ‖∑ i, d i * z i x‖^2 := by
    have eq : (∑ i, d i * z i x) = (Real.sqrt (P x) : ℂ) * ∑ i, d i * r i x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    rw [eq,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hn x)]
  have a (x : X) : P x * avg (fun i => ‖r i x‖^2) = (∑ i, ‖z i x‖^2)/3 := by
    simp only [z,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hn x),
      avg,Fin.sum_univ_three,← mul_add,mul_div_assoc]
  simp_rw [e,a]
  refine ⟨m'.norm.integrable_sq,
    (integrable_finset_sum _ fun i _ => (zi i).norm.integrable_sq).div_const _,?_⟩
  rw [power mp z law zi,integral_div,integral_finset_sum _ fun i _ => (zi i).norm.integrable_sq]

include mp wr in
theorem signed_test (P : C(X,ℝ)) (inv : ∀ i, ∀ᵐ x ∂μ, P (f i x) = P x) :
    (∫ x, P x * ‖∑ i, d i * r i x‖^2 ∂μ) =
      (∑ i, ‖d i‖^2) * ∫ x, P x * avg (fun i => ‖r i x‖^2) ∂μ := by
  obtain ⟨a,b,e⟩ := test_nonneg r mp wr d (fun x => max (P x) 0)
    (P.continuous.max continuous_const) (fun _ => le_max_right _ _)
    (fun i => (inv i).mono fun _ h => congrArg (fun y => max y 0) h)
  obtain ⟨u,v,k⟩ := test_nonneg r mp wr d (fun x => max (-(P x)) 0)
    (P.continuous.neg.max continuous_const) (fun _ => le_max_right _ _)
    (fun i => (inv i).mono fun _ h => congrArg (fun y => max (-y) 0) h)
  have id (x : X) (y : ℝ) : P x*y = max (P x) 0*y - max (-P x) 0*y := by
    rcases le_total (P x) 0 with h|h
    · simp [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
  simp_rw [id]
  rw [integral_sub a u,integral_sub b v,e,k,mul_sub]
end Energy

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors}
namespace Quadratics
variable {Q : Type} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q]
    (m : Quadratics q b) (c : Tube.Centered p) (h : Patches q) (t : Weight.Periods m.d Q)

include c h in
theorem invariant (v w : First.V) {t0 : ℝ} (size : t0^2 = First.sq v + First.sq w)
    (P : C(X,ℝ)) (inv : ∀ i, ∀ᵐ x ∂area ν, P (q.orbit.mirrors.g i x) = P x) :
    (∫ x, P x * ‖Deformation.combine v w (m.row t x)‖^2 ∂area ν) =
      t0^2 * ∫ x, P x * avg (fun i => ‖m.row t x i‖^2) ∂area ν := by
  let d (i : Fin 3) := (w i:ℂ) - (v i:ℂ)*Complex.I
  have d2 (i : Fin 3) : ‖d i‖^2 = w i^2+v i^2 := by
    simp [d,Complex.sq_norm,Complex.normSq_apply]
    ring
  have ds : (∑ i, ‖d i‖^2) = t0^2 := by
    simp only [Fin.sum_univ_three,d2,size,First.sq]
    ring
  have eq := Energy.signed_test m.corrected q.orbit.mirrors.mp
    (weight_law q b m.corrected (m.corrected_law c h)) d P inv
  rw [ds] at eq
  have row : ∀ᵐ x ∂area ν, m.row t x = fun i => m.corrected i x :=
    (ae_all_iff.mpr (m.point_rep t)).mono fun _ k => funext k
  refine Eq.trans ?_ (Eq.trans eq ?_)
  · apply integral_congr_ae
    filter_upwards [row] with x k
    rw [k]
    rfl
  · apply congrArg (t0^2 * ·)
    apply integral_congr_ae
    filter_upwards [row] with x k
    rw [k]

#print axioms invariant
end Quadratics
end
end Bolza.Quasi.Surface
