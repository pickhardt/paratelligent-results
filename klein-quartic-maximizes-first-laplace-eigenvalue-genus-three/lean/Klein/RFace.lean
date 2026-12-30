import RSurject
import RArea

/-! The chamber permutations descend through the deck quotient. Face
area control and injectivity can therefore be checked on the single
distinguished face when the area downstairs is invariant. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Canonical Symmetry.Projective Topology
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

omit [TopologicalSpace S] in
theorem right_inverse (a : Triangulation H μ ν g) (k : Symmetry.G) (x : S) :
    a.move slides k (a.move slides (relative k 0) x) = x :=
  (a.move_times k _ 0 (times_relative k 0) x).symm.trans (a.move_one x)

omit [TopologicalSpace S] in
theorem left_inverse (a : Triangulation H μ ν g) (k : Symmetry.G) (x : S) :
    a.move slides (relative k 0) (a.move slides k x) = x :=
  (a.move slides k).injective (right_inverse a k _)

omit [TopologicalSpace S] in
theorem normalize (a : Triangulation H μ ν g) (i : Symmetry.G) (x : S) (h : a.label x = i) :
    a.move slides (relative i 0) x = a.basePoint x := by
  subst i
  apply (a.move slides _).injective
  rw [right_inverse,a.rebuild]

variable [CompactSpace S] (r : Layout a) (h : r.Fundamental)

def descendMove (k : Symmetry.G) (p : KleinCurve) :=
  r.proj (a.move slides k ((r.onto h) p).choose)

theorem descendMove_at (k : Symmetry.G) (x : S) :
    r.descendMove h k (r.proj x) = r.proj (a.move slides k x) :=
  r.permutes k ((r.onto h) (r.proj x)).choose_spec

theorem descendMove_cont (k : Symmetry.G) : Continuous (r.descendMove h k) := by
  apply (r.quotient h).continuous_iff.mpr
  have e : (r.descendMove h k) ∘ r.proj = r.proj ∘ a.move slides k :=
    funext (r.descendMove_at h k)
  rw [e]
  exact r.proj_cont.comp (r.motion k)

def action (k : Symmetry.G) : KleinCurve ≃ₜ KleinCurve where
  toFun := r.descendMove h k
  invFun := r.descendMove h (relative k 0)
  left_inv p := by
    obtain ⟨x,rfl⟩ := r.onto h p
    rw [r.descendMove_at,r.descendMove_at,left_inverse]
  right_inv p := by
    obtain ⟨x,rfl⟩ := r.onto h p
    rw [r.descendMove_at,r.descendMove_at,right_inverse]
  continuous_toFun := r.descendMove_cont h _
  continuous_invFun := r.descendMove_cont h _

theorem action_at (k : Symmetry.G) (x : S) :
    r.action h k (r.proj x) = r.proj (a.move slides k x) :=
  r.descendMove_at h k x

omit [CompactSpace S] in
theorem inject_from_zero
    (inj : ∀ x y, a.label x = 0 → a.label y = 0 → r.proj x = r.proj y → x = y)
    (x y : S) (e : a.label x = a.label y) (u : r.proj x = r.proj y) : x = y := by
  let k := relative (a.label y) 0
  have lx : a.label (a.move slides k x) = 0 := by
    rw [normalize _ _ _ e,a.label_base]
  have ly : a.label (a.move slides k y) = 0 := by
    rw [normalize _ _ _ rfl,a.label_base]
  exact (a.move slides k).injective (inj _ _ lx ly (r.permutes k u))

variable [T2Space S] [BorelSpace S] (ρ : Measure KleinCurve) [IsFiniteMeasure ρ]
  (mass : ρ.real Set.univ = 8 * Real.pi)
  (inv : ∀ k, MeasurePreserving (r.action h k) ρ ρ)
  (inj : ∀ x y, a.label x = 0 → a.label y = 0 → r.proj x = r.proj y → x = y)
  (base : ∀ E : Set S, IsCompact E → (∀ x ∈ E, a.label x = 0) → ρ (r.proj '' E) ≤ μ E)

omit [IsFiniteMeasure ρ] [T2Space S] [BorelSpace S] in
include inv in
theorem image_area (k : Symmetry.G) (E : Set S) (c : IsCompact E) :
    ρ (r.proj '' (a.move slides k '' E)) = ρ (r.proj '' E) := by
  have e : r.proj '' (a.move slides k '' E) = r.action h k '' (r.proj '' E) := by
    rw [Set.image_image,Set.image_image]
    exact congrArg (fun f => f '' E) (funext (fun x => (r.action_at h k x).symm))
  have m := ((c.image r.proj_cont).image (r.action h k).continuous).isClosed.measurableSet
  rw [e,← (inv k).measure_preimage m.nullMeasurableSet,
      Set.preimage_image_eq _ (r.action h k).injective]

omit [IsFiniteMeasure ρ] in
include inv base in
theorem area_from_zero (i : Symmetry.G) (E : Set S) (c : IsCompact E)
    (l : ∀ x ∈ E, a.label x = i) : ρ (r.proj '' E) ≤ μ E := by
  let k := relative i 0
  have cc := c.image (r.motion k)
  have vol := (a.iso slides k).measure_preimage cc.isClosed.measurableSet.nullMeasurableSet
  rw [Set.preimage_image_eq _ (a.move slides k).injective] at vol
  have e : ∀ x ∈ a.move slides k '' E, a.label x = 0 := by
    rintro _ ⟨x,hx,rfl⟩
    rw [normalize _ _ _ (l x hx),a.label_base]
  exact (r.image_area h ρ inv k E c).symm.trans_le ((base _ cc e).trans_eq vol.symm)

def faceArea : FaceArea a r.proj where
  area := ρ
  total := mass
  label := r.label
  injective := r.inject_from_zero inj
  local_area := r.area_from_zero h ρ inv base

#print axioms action
#print axioms faceArea

end Layout
end
end Klein.Stability.Tiles.Triangulation
