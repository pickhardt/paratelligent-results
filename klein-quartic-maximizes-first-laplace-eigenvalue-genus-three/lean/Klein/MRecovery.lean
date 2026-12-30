import LShared
import MCGeometry
import MGCuts
import MWSurface
import HDegree
import HSpectral
import JTorus
import JGIntegral
import HNormal
import MarkRigidity
import ClassifyAll

/-! # Recovering a marked metric from spectral and geometric data -/
namespace Klein.SpectralSurface
open MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 7200000
set_option maxRecDepth 48000

variable {X M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {eig : X → ℝ} {K x : X} {model : E → X} {atlas : Pants.Atlas M K model}

structure Competitor (atlas : Pants.Atlas M K model) (eig : X → ℝ) (x : X) where
  lam : ℕ → ℝ
  first : lam 0 = eig x
  l : ℕ → ℝ
  torus : ℕ → ℕ → ℕ → Prop
  ordered : Monotone lam
  sorted : Monotone l
  crossing : KMP.Data lam
  selberg : StandardTrace lam l
  raw : Primitive.SurfaceData (eig x) l torus
  normal : Sys.Normal raw.area (l 0)
  tubes : Spline.Deck.Patches.Window.Data raw
  cut : l 18 < 4.19 → Free torus → Pants.GeometricCuts atlas x raw.cycles

abbrev Competitor.real (a : Competitor atlas eig x) := a.raw.geodesics
abbrev Competitor.area (a : Competitor atlas eig x) := a.raw.area
abbrev Competitor.geometry (a : Competitor atlas eig x) := a.real.geometry

theorem Competitor.recover (a : Competitor atlas eig x) (mode : Sys.FirstMode) (high : G ≤ eig x) :
    (∀ i, 3.92932 < a.l i) ∧ Monotone a.l ∧ a.l 18 < 4.19 ∧
    ∃ b : MetricCase X M E K x a.l, ∀ h, ‖h‖ ≤ 0.065 → b.forget (b.P h) = model h := by
  have h : G ≤ a.lam 0 := a.first.symm ▸ high
  letI := a.area.measurable
  let tests := TestData.ofCylinder (a.normal.cylinder a.first) mode a.ordered a.sorted a.selberg
  let t := tests.tests
  let d := SpectralFrame.data t.ordered h (a.crossing.frame tests h)
  have sys := t.sys d
  have rows := rowsOfTests t d
  obtain ⟨_,_,w,_⟩ := orderStatistics rows
  have short (i : ℕ) (hi : i < 19) : a.l i < 4.19 :=
    lt_of_le_of_lt (t.sorted (show i ≤ 18 by omega)) w
  have box (i : ℕ) (hi : i < 19) : a.l i / 2 ∈ Torus.box := by
    constructor <;> linarith only [sys i,short i hi]
  have free : Free a.torus := by
    intro i j k ij jk hk tor
    have bound := a.tubes.lower high sys t.sorted w ij jk hk tor (box i (by omega)) (box j (by omega)) (box k hk)
    linarith only [bound,tripleUpper rows ij jk hk]
  have gap : 2.617 ≤ eig x := le_trans (by norm_num [G] : (2.617:ℝ) ≤ G) high
  obtain ⟨data,disjoint,rank⟩ := (a.geometry.ribbon sys t.sorted).reduce gap sys t.sorted w free
  have system := data.system gap sys t.sorted w free
  have graph := Six.classifyAll system disjoint data.signed rank
  exact ⟨sys,t.sorted,w,atlas.marking (x:=x) a.geometry gap sys t.sorted w free (Pants.OrientedCuts.charts (u:=a.geometry) ((a.cut w free).oriented sys short)) (Mark.refineClassification graph)⟩


#print axioms Competitor.recover
end
end Klein.SpectralSurface
