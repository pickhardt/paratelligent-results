import TwentyOrbit
import TwentyLiftRel
import TwentyDisjoint
import TwentyArea

/-! # Coverage by minimization over a finite orbit -/
namespace Bolza.Quasi.Mirrors
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 15000
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    {ν : Measure X} {p : X → ℂ → X} {o : X} {f : Frame (Surface.area ν)}
    (h : Lifts (p o) (f.g 0) (f.g 1) (f.g 2))
    (centered : Tube.Centered p) (charts : ∀ x, Disk.Chart ν (p x))
include h centered charts

theorem hit {y : X} (outside : y ∉ f.closed o) :
    y ∈ ⋃ k, f.act (Flag.word k) '' baseTile p o := by
  have a := h.relations (onto_center centered o)
  obtain ⟨z,hz,mem,mini⟩ := least centered charts o (f.finite y) ⟨y,f.self_mem y⟩
  have nz : z ≠ 0 := by
    intro e
    rw [e,centered.center] at mem
    exact outside (Frame.reverse a mem)
  let S := {w : ℂ | ‖w‖ < 1 ∧ p o w ∈ f.closed y}
  have rot : ∀ w ∈ S, spin w ∈ S := by
    rintro w ⟨u,v⟩
    exact ⟨spin_inside u,by rw [← h.rot _ u]; exact Frame.stable a v 1⟩
  have flip : ∀ w ∈ S, star w ∈ S := by
    rintro w ⟨u,v⟩
    exact ⟨star_inside u,by rw [← h.flip _ u]; exact Frame.stable a v 0⟩
  obtain ⟨w,⟨u,v⟩,r,l,b,d⟩ := wedge S rot flip (z:=z) ⟨hz,mem⟩ nz
  have side : 2*w.re ≤ Triangle.a*(1+‖w‖^2) := by
    by_contra! lt
    have c : p o (circle w) ∈ f.closed y := by
      rw [← h.cross _ u]
      exact Frame.stable a v 2
    exact not_le.mpr (circle_shorter u lt) (r.trans_le (mini _ (circle_inside u) c))
  have t : Triangle.cpx.symm w ∈ Triangle.T := by
    have e := Triangle.radius (Triangle.cpx.symm w)
    rw [Triangle.cpx.apply_symm_apply] at e
    refine ⟨l,b,d,?_,?_⟩
    · rw [← e]; exact pow_lt_one₀ (norm_nonneg _) u (by decide)
    · rw [← e]; exact side
  obtain ⟨k,he⟩ := Frame.reverse a v
  exact mem_iUnion.mpr ⟨k,p o w,⟨Triangle.cpx.symm w,t,by simp⟩,he⟩


theorem cover :
    (⋃ k, f.act (Flag.word k) '' baseTile p o) =ᵐ[Surface.area ν] univ := by
  haveI : NoAtoms ν := by
    constructor
    intro x
    have c := (charts x).area {0} (measurableSet_singleton 0)
      (Set.singleton_subset_iff.mpr (Metric.mem_ball_self one_pos)) (Set.injOn_singleton _ _)
    rw [Set.image_singleton,centered.center] at c
    simpa using c
  apply Measure.ae_smul_measure
  filter_upwards [ae_iff.mpr (show ν {y | ¬ y ∉ f.closed o} = 0 by
    simpa using (f.finite o).countable.measure_zero ν)] with y hy
  exact propext ⟨fun _ => mem_univ y,fun _ => hit h centered charts hy⟩

variable [BorelSpace X] [IsProbabilityMeasure ν]

def atlas96 (sys : PeriodDisk.BolzaSystole p) : SectorOrbit (Surface.area ν) p where
  center := o
  mirrors := f
  word := Flag.word
  zero := Flag.word_zero
  separated := orbit_disjoint sys charts o f Flag.word Triangle.area_total.le (cover h centered charts)
  cover := cover h centered charts

#print axioms hit
#print axioms atlas96
end
end Bolza.Quasi.Mirrors
