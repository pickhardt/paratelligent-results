import FHData
import FHRows

/-!
# Recovering the marked metric from a direct systole estimate

The same estimate that suppresses the repeated orbits also places the
first nineteen half-lengths in the interval used by the torus certificate.
-/
namespace Klein.CellComparison
open Stability Spline.Deck.Patches.Window
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 9000000
set_option synthInstance.maxHeartbeats 330000
set_option maxRecDepth 48000
variable {X M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {eig : X → ℝ} {K x : X} {model : E → X} {atlas : Pants.Atlas M K model}

namespace ShortData

abbrev raw (a : ShortData atlas eig x) := a.regions.curves.surface
abbrev geometry (a : ShortData atlas eig x) := a.raw.geodesics.geometry
abbrev torusProp (a : ShortData atlas eig x) := a.regions.curves.domains.supports

/-- The torus calculation uses the lifted fundamental regions and boundary
limits independently of any systolic cylinder. -/
def windows (a : ShortData atlas eig x) : Data a.raw := by
  letI := a.plane.area.measurable
  exact fromRestrictions (q := a.raw) (a.plane.frames.volume a.area) a.plane.frames.recenter
    a.pair a.limits (fun U g h => (a.torus U g h).map TorusData.marking)

theorem recover (a : ShortData atlas eig x) (mirror : Pants.MirrorLaw atlas)
    (sys : 3.92932 < a.l 0) (high : G ≤ eig x) :
    (∀ i, 3.92932 < a.l i) ∧ Monotone a.l ∧ a.l 18 < 4.19 ∧
    ∃ b : MetricCase X M E K x a.l, ∀ h, ‖h‖ ≤ 0.065 → b.forget (b.P h) = model h := by
  have h : G ≤ a.lam 0 := a.first.symm ▸ high
  have lower (i : ℕ) : 3.92932 < a.l i := sys.trans_le (a.sorted (Nat.zero_le i))
  let rows := rows_of_sys a.ordered a.sorted a.crossing a.selberg lower h
  obtain ⟨_, _, w, _⟩ := orderStatistics rows
  have short (i : ℕ) (hi : i < 19) : a.l i < 4.19 :=
    lt_of_le_of_lt (a.sorted (show i ≤ 18 by omega)) w
  have box (i : ℕ) (hi : i < 19) : a.l i / 2 ∈ Torus.box := by
    constructor <;> linarith only [lower i, short i hi]
  have free : Free a.torusProp := by
    intro i j k ij jk hk tor
    have bound := a.windows.lower high lower a.sorted w ij jk hk tor
      (box i (by omega)) (box j (by omega)) (box k hk)
    linarith only [bound, tripleUpper rows ij jk hk]
  have gap : 2.617 ≤ eig x := le_trans (by norm_num [G] : (2.617 : ℝ) ≤ G) high
  obtain ⟨data, disjoint, rank⟩ := (a.geometry.ribbon lower a.sorted).reduce gap lower a.sorted w free
  have system := data.system gap lower a.sorted w free
  have graph := Six.classifyAll system disjoint data.signed rank
  have cuts := ((a.plan w free).cuts mirror).oriented lower short
  exact ⟨lower, a.sorted, w, atlas.marking (x := x) a.geometry gap lower a.sorted w free
    (Pants.OrientedCuts.charts (u := a.geometry) cuts) (Mark.refineClassification graph)⟩

#print axioms windows
#print axioms recover
end ShortData
end
end Klein.CellComparison
