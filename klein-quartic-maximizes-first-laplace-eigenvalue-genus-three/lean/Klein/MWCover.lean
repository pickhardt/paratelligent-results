import MWAlign
/-! At a crossing, reduce the two longitudinal coordinates modulo
their own periods. The normal coordinates are untouched. -/
namespace Klein.Spline.Deck.Patches
open MeasureTheory Real Torus Axis Set Finset
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 32000

namespace Window

open Primitive.Lifted
variable {l : ℕ → ℝ} {ell a b c : ℝ} {C : Family l}

def reduce (C : Family l) (i : ℕ) (s : ℝ) (p : Plane) : Plane :=
  (p.1,toIcoMod (C.positiveLength i) 0 (s+long p))

theorem reduced (r : Recenter C) (i : ℕ) (s : ℝ) (p : Plane) :
    (chart C i 0).map (Fermi.plane (reduce C i s p).1 (reduce C i s p).2) =
      (chart C i s).map p := by
  rw [slide r i s p]
  exact (wrap r i p.1).sub_zsmul_eq (x:=s+long p) (toIcoDiv (C.positiveLength i) 0 (s+long p))

structure Geometry (C : Family l) [MeasurableSpace C.Point] (μ : Measure C.Point) : Prop where
  sys : ∀ i, 3.92932 < l i
  sorted : Monotone l
  area : Volume C.toCover μ
  center : Recenter C
variable [MeasurableSpace C.Point] {μ : Measure C.Point} (B : Geometry C μ)
variable {i j k : ℕ} {x : C.Point}


abbrev Geometry.proj (w : Frame C.toCover) := B.area.project B.sys B.sorted w
abbrev Geometry.A (i : ℕ) (h : l i/2 ∈ box) (x : C.Point) :=
  (tube (B.sys 0) h).points (B.proj (chart C i 0)) x

theorem Geometry.member (h : l i/2 ∈ box) {p : Plane} :
    p ∈ B.A i h x ↔ p.1 ∈ band ∧ p.2 ∈ Ico (0:ℝ) (l i) ∧
    (chart C i 0).map (Fermi.plane p.1 p.2) = x := by
  rw [Geometry.A,Grid.mem]
  exact and_assoc

def Geometry.single (i : ℕ) (h : l i/2 ∈ box) (f : Field) (x : C.Point) :=
  ∑ p ∈ B.A i h x, eval f p.1

theorem Geometry.hit (h : l i/2 ∈ box) (s : ℝ) (p : Plane)
    (a : p.1 ∈ band) (e : (chart C i s).map p = x) : reduce C i s p ∈ B.A i h x :=
  (B.member h).mpr ⟨a,toIcoMod_mem_Ico' (C.positiveLength i) _,(reduced B.center i s p).trans e⟩

theorem flip_abs (r x : ℝ) : |flip r*x| = |x| := by
  unfold flip;split <;> simp

theorem signed (f : Field) (r x : ℝ) : eval f (flip r*x) = eval f x := by
  simp [eval,ix,frac,flip_abs]

#print axioms Geometry.hit

end Window
end
end Klein.Spline.Deck.Patches
