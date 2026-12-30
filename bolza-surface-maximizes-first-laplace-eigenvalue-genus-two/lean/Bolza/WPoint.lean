import EighteenMassTriple
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Complex.Basic

/-! # Pointwise density witnesses from almost everywhere estimates

The uncorrected fields need not extend continuously over tile edges.
Keep the disk coordinate and both triples of magnitudes as compact
auxiliary variables. Their projection to the density coordinate is
closed. Only the corrected density must be continuous. -/
namespace Bolza.MassField.PointSample
open MeasureTheory Set Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

private theorem series_cont (p : List ℝ) : Continuous (fun z : ℂ => Radial.series z p) := by
  induction p with
  | nil => simp only [Radial.series]; exact continuous_const
  | cons a p ih => simp only [Radial.series]; exact continuous_const.add (continuous_id.mul ih)

theorem density_cont (n : ℝ) : Continuous (fun z : ℂ => Radial.density z n) := by
  have a : Continuous Radial.A := (series_cont _).comp (continuous_id.pow 8)
  have b : Continuous Radial.B := (series_cont _).comp (continuous_id.pow 8)
  have c : Continuous Radial.C := (series_cont _).comp (continuous_id.pow 8)
  unfold Radial.density Radial.q₁ Radial.q₂ Radial.q₃
  fun_prop

private abbrev Vars := ℂ × (Fin 3 → ℝ) × (Fin 3 → ℝ)
private def avgSq (a : Fin 3 → ℝ) := (a 0^2 + a 1^2 + a 2^2) / 3
private def feasible (n err : ℝ) : Set Vars :=
  {v | ‖v.1‖^2 ≤ 0.17 ∧ (∀ i, |v.2.1 i| ≤ 0.535) ∧ (∀ i, |v.2.2 i| ≤ 0.535) ∧
       (∀ i, 2 * 0.535 * |v.2.2 i - v.2.1 i| ≤ err) ∧
       Radial.density v.1 n = avgSq v.2.1}

private theorem compact_feasible (n err : ℝ) : IsCompact (feasible n err) := by
  apply (isCompact_closedBall (0:Vars) 1).of_isClosed_subset
  · unfold feasible
    simp only [setOf_and,setOf_forall]
    refine IsClosed.inter (isClosed_le (by fun_prop) continuous_const)
      (IsClosed.inter (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const)
      (IsClosed.inter (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const)
      (IsClosed.inter (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const)
        (isClosed_eq ((density_cont n).comp continuous_fst) ?_))))
    unfold avgSq
    fun_prop
  · rintro v ⟨hd,ho,hp,_,_⟩
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff]
    refine ⟨le_of_sq_le_sq (by linarith only [hd]) zero_le_one,?_,?_⟩
    · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
        by rw [Real.norm_eq_abs]; linarith only [ho i]
    · exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
        by rw [Real.norm_eq_abs]; linarith only [hp i]

/-- The allowed density values form a compact set for every choice of parameters. -/
theorem compact (n err : ℝ) : IsCompact {v | Nonempty (PointSample n err v)} := by
  let output : Vars → ℝ := fun v => avgSq v.2.2
  have h : Continuous output := by unfold output avgSq; fun_prop
  have e : {v | Nonempty (PointSample n err v)} = output '' feasible n err := by
    ext v
    constructor
    · rintro ⟨s⟩
      exact ⟨(s.point,s.orig,s.proj),⟨s.inside,s.before,s.after,fun i =>
        (mul_le_mul_of_nonneg_left (s.distance i) (by norm_num : (0:ℝ) ≤ 2*0.535)).trans
          s.loss,s.raw⟩,s.value.symm⟩
    · rintro ⟨w,⟨hw,a,b,c,d⟩,rfl⟩
      refine ⟨⟨w.1,hw,w.2.1,w.2.2,err/(2*0.535),?_,a,b,?_,d,rfl⟩⟩
      · exact (mul_div_cancel₀ err (by norm_num : (2:ℝ)*0.535 ≠ 0)).le
      · intro i
        rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2*0.535),mul_comm]
        exact c i
  rw [e]
  exact (compact_feasible n err).image h

theorem everywhere {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {n err : ℝ} {F : X → ℝ} (hF : Continuous F)
    (h : ∀ᵐ x ∂μ, Nonempty (PointSample n err (F x))) (x : X) :
    Nonempty (PointSample n err (F x)) := by
  have cl : IsClosed {x | Nonempty (PointSample n err (F x))} :=
    (compact n err).isClosed.preimage hF
  have hx := Measure.dense_of_ae h x
  rw [cl.closure_eq] at hx
  exact hx

#print axioms compact
#print axioms everywhere
end
end Bolza.MassField.PointSample
