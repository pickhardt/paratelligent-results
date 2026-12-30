import RFace
import RWindow

/-! The action on the quotient transports the entire centered chart.
Invariance of area thus reduces all patch identities to one face. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Canonical Symmetry.Projective _root_.Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32000

local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

variable {S B H : Type} [TopologicalSpace S] [MeasurableSpace S] [MeasurableSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure S} {ν : Measure B}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] {g : ℝ} {a : Triangulation H μ ν g}

namespace Layout
variable [CompactSpace S] (r : Layout a)

theorem action_window (h : r.Fundamental) (k : Symmetry.G) (x : S) (z : ℂ) :
    r.window (a.move slides k x) z = r.action h k (r.window x z) := by
  by_cases hz : ‖z‖ < 1
  · obtain ⟨y,hy⟩ := r.onto h (r.window x z)
    rw [← hy,r.action_at,r.window_in _ hz]
    rw [r.window_in _ hz] at hy
    exact (ofCone_eq _ _).mpr (r.translate k (x:=x) (y:=y) (w:=0) hz (by simp)
      ((ofCone_eq _ _).mp hy.symm))
  · simp only [window,dif_neg hz,r.action_at]

theorem all_windows (h : r.Fundamental) (ρ : Measure KleinCurve) [IsFiniteMeasure ρ]
    (inv : ∀ k, MeasurePreserving (r.action h k) ρ ρ)
    (base : ∀ x, a.label x = 0 → ∀ E : Set ℂ, IsCompact E → E ⊆ closedBall (0:ℂ) 0.753 →
      ρ (r.window x '' E) = hyperbolicPatch E)
    (x : S) (E : Set ℂ) (c : IsCompact E) (u : E ⊆ closedBall (0:ℂ) 0.753) :
    ρ (r.window x '' E) = hyperbolicPatch E := by
  have e : r.window x '' E = r.action h (a.label x) '' (r.window (a.basePoint x) '' E) := by
    rw [Set.image_image]
    apply congrArg (fun f => f '' E)
    funext z
    exact (congrArg (fun y => r.window y z) (a.rebuild x).symm).trans
      (r.action_window h (a.label x) (a.basePoint x) z)
  have v : E ⊆ ball (0:ℂ) 1 := u.trans (closedBall_subset_ball (by norm_num))
  have m := ((c.image_of_continuousOn ((r.window_continuous (a.basePoint x)).mono v)).image
    (r.action h (a.label x)).continuous).isClosed.measurableSet
  rw [e,← (inv (a.label x)).measure_preimage m.nullMeasurableSet,
    Set.preimage_image_eq _ (r.action h (a.label x)).injective]
  exact base _ (a.label_base x) _ c u

#print axioms action_window
#print axioms all_windows
end Layout
end
end Klein.Stability.Tiles.Triangulation
