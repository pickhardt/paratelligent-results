import XStep
import XPeriod
import XTurn
/-! The period and all eighteen placements follow from the matching
of the outgoing and incoming tangent directions. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric

def axisPlacement (n : ℕ) := (run n).comp (straighten (pathWall n))

theorem place_cancel (n : ℕ) {z : ℂ} (h : ‖z‖ < 1) :
    (travelMotion n).atZ ((axisPlacement n).atZ z) = (chartMotion n).atZ z := by
  have k := (axisPlacement n).maps h
  have l : (intoWall n).atZ ((axisPlacement n).atZ z) = z :=
    (axisPlacement n).injective_at ((intoWall n).maps k) h (intoWall_eq n k)
  rw [travelMotion,Motion.comp_apply _ _ k,l]

theorem origin_motion {z : ℂ} (h : ‖z‖ < 1) :
    anchor.atZ z = (travelMotion 0).atZ z := by
  let u := (intoWall 0).atZ z
  have a : ‖u‖ < 1 := (intoWall 0).maps h
  have e : (straighten (pathWall 0)).atZ u = z := by
    have t : (axisPlacement 0).atZ u = z := intoWall_eq 0 h
    rw [axisPlacement,Motion.comp_apply _ _ a,run,Motion.comp_apply _ _ ((straighten _).maps a),
      offset,show backwards 0 = false from rfl,mark_zero] at t
    simpa [boost,reversal,Motion.atZ] using t
  rw [travelMotion,Motion.comp_apply _ _ h]
  exact (congrArg anchor.atZ e.symm).trans
    ((anchor_eq u a).trans (chartMotion_apply 0 (by decide) a).symm)

theorem matched (n : ℕ) (hn : n < 18) : Turn n := by
  unfold Turn node
  rw [stop_end,(path_step n hn).1]
  exact spin_axis _ _

theorem develop (n : ℕ) (hn : n ≤ 18)
    {z : ℂ} (h : ‖z‖ < 1) : Related gamma (anchor.atZ z) ((travelMotion n).atZ z) := by
  induction n with
  | zero => rw [origin_motion h]; exact orbit_refl _
  | succ n ih =>
    obtain ⟨k,hk,e⟩ := step_motion n hn (matched n hn)
    exact orbit_trans (anchor.maps h) (ih (by omega))
      ⟨k,hk,((k.comp_apply (travelMotion n) h).symm.trans (congrArg (fun p => Motion.atZ p z) e))⟩

theorem alignment : Alignment := by
  have m : ∀ᶠ z in 𝓝 (0:ℂ), ‖z‖ < 1 :=
    continuousAt_id.norm.eventually (gt_mem_nhds (by simp : ‖id (0:ℂ)‖ < 1))
  constructor
  · intro n _ hn
    apply overlap _ _ (by simp : ‖(0:ℂ)‖ < 1)
    filter_upwards [m] with z hz
    rw [Motion.comp_apply _ _ hz,← place_cancel n hz]
    exact develop n hn.le ((axisPlacement n).maps hz)
  · suffices a : ∃ f ∈ gamma, f.comp anchor = anchor.comp (boost (mark 18)) by
      obtain ⟨f,hf,l⟩ := a
      exact ⟨f,hf,l.symm⟩
    apply overlap _ _ (by simp : ‖(0:ℂ)‖ < 1)
    filter_upwards [m] with z hz
    have d := develop 18 le_rfl ((boost (mark 18)).maps hz)
    rw [← Motion.comp_apply (travelMotion 18) _ hz,period_eq,← origin_motion hz] at d
    rw [Motion.comp_apply _ _ hz]
    exact orbit_symm (anchor.maps ((boost _).maps hz)) d

def tube : Tube :=
  stripTube anchor (fun _ _ => Filter.Eventually.of_forall (strip_wrap _ alignment.period))
    (fun n hn => by
      rcases Nat.eq_zero_or_pos n with rfl|h
      · exact initial straighten_W
      · exact fits straighten_W n hn (alignment.edges n h hn))

#print axioms alignment
#print axioms tube
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
