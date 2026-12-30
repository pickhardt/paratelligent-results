import RWindowLocal
import RArea

/-! Local hyperbolic area preservation bounds the measure of the image
of each compact subset, even if different neighborhoods overlap in the
target. An extra compact set keeps track of previously processed pieces. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory ComplexTest Symmetry.Canonical ComplexColumn _root_.Metric
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 29000

local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

def PatchLaw (ρ : Measure KleinCurve) (f : ℂ → KleinCurve) :=
  ∀ z ∈ closedBall (0:ℂ) 0.753, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
    ∀ E : Set ℂ, IsCompact E → E ⊆ U → E ⊆ closedBall (0:ℂ) 0.753 →
      ρ (f '' E) = hyperbolicPatch E

namespace PatchLaw

variable {ρ : Measure KleinCurve} {f : ℂ → KleinCurve}

theorem bound [IsFiniteMeasure ρ] (l : PatchLaw ρ f) (cf : ContinuousOn f (ball (0:ℂ) 1))
    (E : Set ℂ) (h : IsCompact E) (u : E ⊆ closedBall (0:ℂ) 0.753) :
    ρ (f '' E) ≤ hyperbolicPatch E := by
  let K := closedBall (0:ℂ) 0.753
  let good := fun A : Set ℂ => ρ (f '' A) ≤ hyperbolicPatch A
  let P := fun T : Set ℂ => ∀ A : Set ℂ, IsCompact A → A ⊆ closure T → A ⊆ K →
    ∀ B : Set ℂ, IsCompact B → B ⊆ K → good B → good (A ∪ B)
  have all : P K := by
    refine (isCompact_closedBall _ _).induction_on (p:=P) ?_ ?_ ?_ ?_
    · intro A _ hA _ B _ _ g
      rw [closure_empty,Set.subset_empty_iff] at hA
      rwa [hA,Set.empty_union]
    · intro L R sub ih A cA hA
      exact ih A cA (hA.trans (closure_mono sub))
    · intro L R l r A cA hA sA B cB sB gB
      rw [closure_union] at hA
      let X := A ∩ closure L
      let Y := A ∩ closure R
      have cX : IsCompact X := cA.inter_right isClosed_closure
      have cY : IsCompact Y := cA.inter_right isClosed_closure
      have sX : X ⊆ K := Set.inter_subset_left.trans sA
      have sY : Y ⊆ K := Set.inter_subset_left.trans sA
      have e : X ∪ Y = A := by
        rw [show X ∪ Y = A ∩ (closure L ∪ closure R) from
          (Set.inter_union_distrib_left _ _ _).symm,Set.inter_eq_self_of_subset_left hA]
      rw [←e,Set.union_assoc]
      exact l X cX Set.inter_subset_right sX _ (cY.union cB) (Set.union_subset sY sB)
        (r Y cY Set.inter_subset_right sY _ cB sB gB)
    · intro z hz
      obtain ⟨U,o,hu,eq⟩ := l z hz
      obtain ⟨T,ht,ct,tu⟩ := exists_mem_nhds_isClosed_subset (o.mem_nhds hu)
      refine ⟨T,mem_nhdsWithin_of_mem_nhds ht,?_⟩
      intro A cA hA sA B cB sB gB
      rw [ct.closure_eq] at hA
      have sub := hA.trans tu
      have m := (cB.image_of_continuousOn
        (cf.mono (sB.trans (closedBall_subset_ball (by norm_num))))).measurableSet
      have i : hyperbolicPatch (A ∩ B) ≤ ρ (f '' A ∩ f '' B) := by
        rw [←eq _ (cA.inter_right cB.isClosed) (Set.inter_subset_left.trans sub)
          (Set.inter_subset_left.trans sA)]
        apply measure_mono
        rintro _ ⟨x,hx,rfl⟩
        exact ⟨⟨x,hx.1,rfl⟩,⟨x,hx.2,rfl⟩⟩
      unfold good
      apply (ENNReal.add_le_add_iff_right (measure_ne_top ρ (f '' A ∩ f '' B))).mp
      rw [Set.image_union,measure_union_add_inter _ m,eq A cA sub sA]
      refine (add_le_add le_rfl gB).trans ?_
      rw [←measure_union_add_inter _ cB.measurableSet]
      exact add_le_add le_rfl i
  simpa only [Set.union_empty] using all E h (u.trans subset_closure) u ∅
    isCompact_empty (Set.empty_subset _) (by simp [good])

#print axioms bound

private theorem ball_positive (r : ℝ) (hr : 0 < r) (u : r ≤ 0.753) :
    hyperbolicPatch (closedBall (0:ℂ) r) ≠ 0 := by
  have d : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (volumeFactor p.1)) := by
    unfold volumeFactor
    fun_prop
  intro h
  rw [hyperbolicPatch,Measure.map_apply polar_measurable measurableSet_closedBall,
    polarArea,withDensity_apply_eq_zero d] at h
  let L := Set.Ioc (0:ℝ) r
  let T := Set.Ioc (0:ℝ) (2 * Real.pi)
  have z : polarRectangle (L ×ˢ T) = 0 := by
    apply measure_mono_null _ h
    intro p hp
    obtain ⟨hp1,hp2⟩ := hp.1
    have less : 0 < 1-p.1^2 := by nlinarith only [hp1,hp2,u]
    constructor
    · change ENNReal.ofReal (volumeFactor p.1) ≠ 0
      apply (ENNReal.ofReal_pos.mpr _).ne'
      unfold volumeFactor
      positivity
    · change circleMap 0 p.1 p.2 ∈ closedBall (0:ℂ) r
      rwa [mem_closedBall,dist_zero_right,norm_circleMap_zero,abs_of_pos hp1]
  have sub : L ⊆ Set.Ioc (0:ℝ) 0.753 := fun _ h => ⟨h.1,h.2.trans u⟩
  rw [polarRectangle,Measure.prod_prod,Measure.restrict_apply measurableSet_Ioc,
    Measure.restrict_apply measurableSet_Ioc,Set.inter_eq_self_of_subset_left sub] at z
  simp only [L,T] at z
  rw [Set.inter_self,Real.volume_Ioc,Real.volume_Ioc,sub_zero,sub_zero] at z
  exact (mul_ne_zero (ENNReal.ofReal_pos.mpr hr).ne'
    (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne') z

theorem positive (l : PatchLaw ρ f) (cf : ContinuousOn f (ball (0:ℂ) 1))
    (V : Set KleinCurve) (o : IsOpen V) (m : f 0 ∈ V) : ρ V ≠ 0 := by
  have c : ContinuousAt f 0 := cf.continuousAt (isOpen_ball.mem_nhds (by simp))
  obtain ⟨U,ou,hu,e⟩ := l 0 (by norm_num [mem_closedBall])
  obtain ⟨ε,p,s⟩ := _root_.Metric.mem_nhds_iff.mp (Filter.inter_mem (ou.mem_nhds hu)
    (c.preimage_mem_nhds (o.mem_nhds m)))
  let r := min (ε/2) 0.753
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have ur : r ≤ 0.753 := min_le_right _ _
  have sub := (closedBall_subset_ball
    (show r < ε from lt_of_le_of_lt (min_le_left _ _) (by linarith only [p]))).trans s
  have a := e _ (isCompact_closedBall _ _) (sub.trans Set.inter_subset_left)
    (closedBall_subset_closedBall ur)
  intro hv
  apply ball_positive r hr ur
  rw [←a]
  exact measure_mono_null (Set.image_subset_iff.mpr (sub.trans Set.inter_subset_right)) hv

#print axioms positive

end PatchLaw
end
end Klein.Stability.Tiles.Triangulation
