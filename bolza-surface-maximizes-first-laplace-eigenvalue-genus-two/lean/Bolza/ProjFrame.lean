import SeventeenShortest
import Mathlib.MeasureTheory.Function.SpecialFunctions.RCLike

/-! # A measurable choice of centered frames

The projections are measurable in the disk variable. Their centered
angles may have been chosen separately at every point. On a local
chart use the angle induced by the disk automorphism that sends its
lift to zero. A finite subcover lets the same choice of frame work
for every disk coordinate at once. -/
namespace Bolza.Tube
open Set Metric Filter Topology MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

variable {X : Type} [MeasurableSpace X] {p : X → ℂ → X}

private def Rotatable (p : X → ℂ → X) (U : Set X) : Prop :=
  ∃ a : X → ℂ, (∀ x, ‖a x‖ = 1) ∧ ∀ z ∈ unitDisk,
    ∃ g : X → X, Measurable g ∧ ∀ x ∈ U, p x (a x * z) = g x

private theorem Rotatable.union {U V : Set X} (m : MeasurableSet U)
    (h : Rotatable p U) (k : Rotatable p V) : Rotatable p (U ∪ V) := by
  classical
  obtain ⟨a,ha,α⟩ := h
  obtain ⟨b,hb,β⟩ := k
  refine ⟨U.piecewise a b,fun x => ?_,fun z hz => ?_⟩
  · by_cases hx : x ∈ U <;> simp [hx,ha,hb]
  · obtain ⟨f,hf,ef⟩ := α z hz
    obtain ⟨g,hg,eg⟩ := β z hz
    refine ⟨U.piecewise f g,hf.piecewise m hg,fun x hx => ?_⟩
    by_cases hu : x ∈ U
    · simpa [hu] using ef x hu
    · simpa [hu] using eg x (hx.resolve_left hu)

private theorem Rotatable.finite (U : X → Set X) (hU : ∀ x, MeasurableSet (U x))
    (a : ∀ x, Rotatable p (U x)) (s : Finset X) : Rotatable p (⋃ x ∈ s, U x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
    exact ⟨fun _ => 1,fun _ => norm_one,fun _ _ => ⟨id,measurable_id,by simp⟩⟩
  | @insert x s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact Rotatable.union (hU x) (a x) ih

private theorem unshift {b z : ℂ} (hb : b ∈ unitDisk) (hz : z ∈ unitDisk) :
    shift b 1 (shift (-b) 1 z) = z := by
  have hn : -b ∈ unitDisk := by simpa [unitDisk,mem_ball] using hb
  suffices ∀ w ∈ unitDisk, shift (-w) 1 (shift w 1 z) = z by
    simpa only [neg_neg] using this (-b) hn
  intro w hw
  have hw' : -w ∈ unitDisk := by simpa [unitDisk,mem_ball] using hw
  have h₁ := shift_denom hw hz
  have h₂ := shift_denom hw' (shift_ball hw (norm_one (α := ℂ)) hz)
  rw [shift, one_mul, div_eq_iff h₂, shift, one_mul, star_neg]
  simp only [Complex.star_def] at h₁ ⊢
  field_simp
  ring

variable [TopologicalSpace X] [BorelSpace X]

private theorem local_rotation (c : Centered p) (m : ∀ x, Measurable (p x)) (o : X) :
    ∃ U : Set X, IsOpen U ∧ o ∈ U ∧ Rotatable p U := by
  classical
  obtain ⟨e,h₀,eq⟩ := c.op o
  let U := e.target ∩ e.symm ⁻¹' unitDisk
  have ho : e 0 = o := (congrFun eq 0).trans (c.center o)
  have hU : o ∈ U := by
    rw [← ho]
    exact ⟨e.map_source h₀,show e.symm (e 0) ∈ unitDisk by
      rw [e.left_inv h₀]; exact mem_ball_self one_pos⟩
  refine ⟨U,e.isOpen_inter_preimage_symm isOpen_ball,hU,?_⟩
  let b := e.target.piecewise e.symm (fun _ => (0 : ℂ))
  have mb : Measurable b :=
    e.continuousOn_symm.measurable_piecewise continuousOn_const e.open_target.measurableSet
  have local_phase (x : X) : ∃ r : ℂ, ‖r‖ = 1 ∧
      ∀ z ∈ unitDisk, x ∈ U → p x (r*z) = p o (shift (-b x) 1 z) := by
    by_cases hx : x ∈ U
    · have ex : b x = e.symm x := by simp [b,hx.1]
      have hbx : b x ∈ unitDisk := ex.symm ▸ hx.2
      have hnx : -b x ∈ unitDisk := by simpa [unitDisk,mem_ball] using hbx
      have px : p o (b x) = x := by rw [ex,← eq,e.right_inv hx.1]
      obtain ⟨r,hr,move⟩ := c.move o _ hbx
      refine ⟨r,hr,fun z hz _ => ?_⟩
      have h := move _ (shift_ball hnx (norm_one (α := ℂ)) hz)
      rw [px] at h
      have e' := unshift hbx hz
      rw [shift,one_mul] at e'
      rw [e'] at h
      exact h
    · exact ⟨1,norm_one,fun _ _ hu => (hx hu).elim⟩
  choose a ha ea using local_phase
  refine ⟨a,ha,fun z hz => ⟨_,?_,fun x => ea x z hz⟩⟩
  exact (m o).comp (measurable_const.mul ((measurable_const.sub mb.neg).div
    (measurable_const.sub ((Complex.continuous_conj.measurable.comp mb.neg).mul_const z))))

/-- One angle per point suffices simultaneously for all disk arguments. -/
theorem Centered.borel_rotation [CompactSpace X] (c : Centered p)
    (m : ∀ x, Measurable (p x)) :
    ∃ a : X → ℂ, (∀ x, ‖a x‖ = 1) ∧
      ∀ z ∈ unitDisk, Measurable (fun x => p x (a x * z)) := by
  choose U hU mid rot using local_rotation c m
  have cover : (univ : Set X) ⊆ ⋃ x, U x := fun x _ => mem_iUnion.mpr ⟨x,mid x⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U hU cover
  obtain ⟨a,ha,h⟩ := Rotatable.finite U (fun x => (hU x).measurableSet) rot s
  refine ⟨a,ha,fun z hz => ?_⟩
  obtain ⟨g,hg,eg⟩ := h z hz
  exact (show (fun x => p x (a x * z)) = g from
    funext fun x => eg x (hs (mem_univ x))).symm ▸ hg

#print axioms Centered.borel_rotation
end
end Bolza.Tube
