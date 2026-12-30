import HWeightTransport
import WActionPhase
import TwentyPull
import ProjSector

/-! A bounded measurable representative of the three quadratic
weights and its equivariance on every chart. -/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors Moment Weight Filter Metric Topology Poincare.Center
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts)
variable (m : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)

theorem triangle_radius {z : Triangle.Plane} (hz : z ∈ Triangle.T) :
    ‖Triangle.cpx z‖ < 1 := by
  have a := Triangle.bound17 hz
  rw [← Triangle.radius] at a
  nlinarith only [a]

omit [T2Space X] in
include m in
theorem weightAt_meas (w : Word) (j : Fin 3) : Measurable fun z => q.weightAt w z j := by
  induction w generalizing j with
  | nil =>
    simp only [weightAt,q.move_nil,seed]
    exact ((Rows.phase_meas centered q.center (charts q.center).meas m).pow_const 2).mul
      (Rows.raw_continuous j).measurable
  | cons i w ih =>
    have A := (q.mirrorGerm.axis_measurable centered m i).comp
      ((q.mirrors.embedding w).measurable.comp (charts q.center).meas)
    have h : Measurable (fun z => State.odd i (q.weightAt w z) j) := by
      obtain ⟨a,h|h⟩ := Rows.step_row i j
      · simp only [h]; exact ih a
      · simp only [h]; exact (ih a).neg
    simp only [weightAt,q.move_cons]
    apply (A.pow_const 2).mul
    by_cases e : i = 1
    · simp only [if_pos e]; subst i; exact h
    · simp only [if_neg e]; exact Complex.continuous_conj.measurable.comp h

def weightCode (j : Fin 3) (k : Fin 96) (z : Triangle.Plane) :=
  q.weightAt (Flag.word k) (Triangle.cpx z) j / (Cub.actual.q : ℂ)

omit [T2Space X] in
theorem weight_bounded : ∃ C : ℝ, ∀ j k z, z ∈ Triangle.T → ‖q.weightCode j k z‖ ≤ C := by
  have h : Continuous Rows.raw := continuous_pi Rows.raw_continuous
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn h.continuousOn
  refine ⟨B / ‖(Cub.actual.q : ℂ)‖,fun j k z hz => ?_⟩
  rw [weightCode,norm_div,weightAt,moveRows,LinearIsometryEquiv.norm_map]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  obtain ⟨a,e⟩ := Rows.row (Flag.word k) j
  have bound := (norm_le_pi_norm (Rows.raw (Triangle.cpx z)) a).trans
    (hB _ (by rw [mem_closedBall,dist_zero_right]; exact (triangle_radius hz).le))
  rcases e with e|e <;> simpa only [e,norm_neg,seed,norm_mul,norm_pow,Rows.phase_unit,
    one_pow,one_mul] using bound

include m in
theorem rawWeights_mem (j : Fin 3) : MemLp (q.newField (q.weightCode j)) ⊤ (area ν) := by
  have M (k : Fin 96) : Measurable (q.weightCode j k) :=
    ((q.weightAt_meas m (Flag.word k) j).comp Triangle.cpx.measurable).div_const _
  obtain ⟨C,h⟩ := q.weight_bounded
  apply memLp_top_of_bound (q.newField_meas _ M).aestronglyMeasurable C
  apply q.transfer
  intro k
  filter_upwards [q.newField_on_ae (q.weightCode j) k,interior_triangle] with z e hz
  rw [e]
  exact h _ _ _ (interior_subset hz)

def rawWeights : Weights ν := fun i =>
  (q.rawWeights_mem m i).toLp (q.newField (q.weightCode i))

theorem rawWeights_on (k : Fin 96) :
    ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q, ∀ j,
      q.rawWeights m j (q.grid.chart k z) = q.weightCode j k z := by
  apply ae_all_iff.mpr
  intro j
  have e : ∀ᵐ x ∂(area ν).restrict (q.grid.tile k), q.rawWeights m j x = q.newField (q.weightCode j) x :=
    ae_restrict_of_ae (q.rawWeights_mem m j).coeFn_toLp
  let C : Triangle.Plane → X := q.grid.chart k
  have ch : MeasurePreserving C (Triangle.area Triangle.P Triangle.Q)
      ((area ν).restrict (q.grid.tile k)) := q.grid.maps k
  filter_upwards [ch.quasiMeasurePreserving.ae e,
    q.newField_on_ae (q.weightCode j) k] with z a b
  exact a.trans b

theorem rawWeights_center :
    ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q, ∃ r : ℂ,
      (‖r‖ = 1 ∧ ∀ w ∈ ball (0:ℂ) 1,
        p (p q.center (Triangle.cpx z)) (Tube.shift (Triangle.cpx z) r w) = p q.center w) ∧
      ∀ i, q.rawWeights m i (p q.center (Triangle.cpx z)) =
        r^2 * (Cert.beltrami (Triangle.cpx z) i.val / (Cub.actual.q : ℂ)) := by
  filter_upwards [q.rawWeights_on m 0,interior_triangle] with z h hz
  have b : Triangle.cpx z ∈ ball (0:ℂ) 1 := by
    rw [mem_ball,dist_zero_right]
    exact triangle_radius (interior_subset hz)
  refine ⟨phase centered q.center (Triangle.cpx z),?_,?_⟩
  · exact ⟨unit centered _ b,fun _ a => Poincare.Center.change centered q.center b a⟩
  · intro i
    refine (h i).trans ?_
    rw [weightCode,weightAt,Flag.word_zero,q.move_nil,seed,mul_div_assoc]
    rfl

theorem rawWeights_base (r : Realization ν p charts) (e : r.orbit.center = q.center) :
    SectorWeights r (q.rawWeights m) := by
  unfold SectorWeights Recenter
  rw [e]
  exact q.rawWeights_center m

theorem weight_step (i : Fin 3) (k : Fin 96) (z : ℂ) (j : Fin 3) :
    q.weightAt (Flag.word (Flag.perm i k)) z j =
      q.mirrorGerm.A i (q.mirrors.act (Flag.word k) (p q.center z)) 1 ^ 2 *
      (if i = 1 then State.odd i (q.weightAt (Flag.word k) z) j
       else star (State.odd i (q.weightAt (Flag.word k) z) j)) := by
  have e (x : X) : q.mirrors.act (Flag.word (Flag.perm i k)) x =
      q.mirrors.act (i :: Flag.word k) x :=
    (Frame.step (f:=q.mirrors) (q.lift.relations (onto_center centered q.center)) i k x).symm
  unfold weightAt
  rw [q.move_eq e,q.move_cons]

theorem rawWeights_law : WeightLaw q.mirrorGerm (q.rawWeights m) := by
  intro i
  apply q.transfer
  intro k
  filter_upwards [q.rawWeights_on m k,q.rawWeights_on m (Flag.perm i k)] with z h g j
  rw [q.step i k,g j,funext h,MirrorGerm.phase,star_star]
  have a : State.odd i (fun t => q.weightCode t k z) j =
      State.odd i (q.weightAt (Flag.word k) (Triangle.cpx z)) j / (Cub.actual.q:ℂ) := by
    obtain ⟨n,e|e⟩ := Rows.step_row i j <;> rw [e,e] <;> simp only [weightCode,neg_div]
  rw [a,weightCode,q.weight_step]
  change _ = q.mirrorGerm.A i (q.mirrors.act (Flag.word k) (p q.center (Triangle.cpx z))) 1 ^ 2 * _
  split <;> simp only [mul_div_assoc,Complex.star_def,map_div₀,Complex.conj_ofReal]

#print axioms rawWeights
#print axioms rawWeights_center
#print axioms rawWeights_base
#print axioms rawWeights_law
end
end Bolza.Quasi.Surface.Layout
