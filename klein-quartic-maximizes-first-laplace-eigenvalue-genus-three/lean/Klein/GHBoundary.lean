import GHomology

/-! # Interpreting the boundary of a three-curve neighborhood

A primitive simple boundary is referred to by its index in the length
spectrum, not by a new free length. Thus the same normal cut law works
both for the original curves and for the straightened triangles.
-/
namespace Klein.Short
open Pf.Homology Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option maxRecDepth 15000

/-- On cutting along a separating geodesic, both pieces have positive
genus. Euler characteristic forces one side to have genus one. -/
structure Sides (S h : ℝ) where
  left : ℕ
  right : ℕ
  euler : (2 * left - 1) + (2 * right - 1) = 4
  first : left = 1 → Nonempty (Fricke S h)
  second : right = 1 → Nonempty (Fricke S h)

theorem Sides.torus {S h : ℝ} (a : Sides S h) : Nonempty (Fricke S h) := by
  have e := a.euler
  have alt : a.left = 1 ∨ a.right = 1 := by omega
  exact alt.elim a.first a.second

/-- Generic cut data at arbitrary primitive indices. -/
structure CutLaws (lam : ℝ) (l : ℕ → ℝ) (v : ℕ → Coordinates)
    (simple : ℕ → Prop) (meet : ℕ → ℕ → ℕ) : Prop where
  self : ∀ i, simple i → meet i i = 0
  reverse : ∀ i j, simple i → simple j → meet i j = 0 → meet j i = 0
  separates : ∀ i, simple i → (∀ t, v i t % 2 = 0) → Nonempty (Sides (l 0) (l i))
  normal : ∀ t : List ℕ, t.Nodup → 1 ≤ t.length → t.length ≤ 2 →
    (∀ i ∈ t, simple i) → (∀ i ∈ t, ∀ j ∈ t, meet i j = 0) →
    Null v t → Collar.NormalCut lam (t.map l).sum t.length

theorem CutLaws.two {lam : ℝ} {l : ℕ → ℝ} {v : ℕ → Coordinates}
    {simple : ℕ → Prop} {meet : ℕ → ℕ → ℕ} (c : CutLaws lam l v simple meet)
    {i j : ℕ} (si : simple i) (sj : simple j) (ne : i ≠ j)
    (d : meet i j = 0) (z : ∀ t, (v i t + v j t) % 2 = 0) :
    Collar.NormalCut lam (l i + l j) 2 := by
  have a : ∀ k ∈ [i,j], simple k := by simp [si,sj]
  have b : ∀ k ∈ [i,j], ∀ m ∈ [i,j], meet k m = 0 := by
    simp [c.self i si,c.self j sj,d,c.reverse i j si sj d]
  have h : Null v [i,j] := by simpa [Null] using z
  simpa using c.normal [i,j] (by simp [ne]) (by simp) (by simp) a b h

/-- A triangular boundary either caps a disk or straightens to a simple
geodesic. The collapsed triangle at a concurrence has angle sum π. -/
structure Face (l : ℕ → ℝ) (v : ℕ → Coordinates) (simple : ℕ → Prop)
    (β p : ℝ) (z : Coordinates) where
  index : Option ℕ
  cap : index = none → 3*β ≤ π ∧ ∀ t, z t % 2 = 0
  edge : ∀ i, index = some i → simple i ∧ (∀ t, v i t % 2 = z t % 2) ∧
    cosh (l i/6) ≤ sin (β/2) * cosh (p/6)

/-- One cap determines the mod-two class of the other boundary. -/
theorem other_side {lam : ℝ} {l : ℕ → ℝ} {v : ℕ → Coordinates}
    {simple : ℕ → Prop} {meet : ℕ → ℕ → ℕ} (c : CutLaws lam l v simple meet)
    {β p q : ℝ} {x y : Coordinates} (f : Face l v simple β p x) (g : Face l v simple β q y)
    (a : f.index = none) {i : ℕ} (b : g.index = some i)
    (z : ∀ t, (x t + y t) % 2 = 0) : Nonempty (Fricke (l 0) (l i)) := by
  have u := g.edge i b
  obtain ⟨s⟩ := c.separates i u.1 (by
    intro t
    have h := u.2.1 t
    have k := (f.cap a).2 t
    have m := z t
    omega)
  exact s.torus

/-- A cap on the hexagon implies the two triangular boundaries carry
the same class. The opposite angular inequalities prevent a second cap. -/
inductive Hexagon (l : ℕ → ℝ) (P β : ℝ) (z : Coordinates) : Type
  | cap (θ : ℝ) (area : 2*π < 6*β) (null : ∀ t, z t % 2 = 0)
      (pos : 0 ≤ θ) (regular : sin θ * cosh (P/12) = cos (π/6))
      (maximal : 2*θ ≤ π-β)
  | edge (i : ℕ) (ann : cosh (l i/12) ≤ cos (β/2) * cosh (P/12))

def Hexagon.capped {l P β z} (b : Hexagon l P β z) : Prop :=
  match b with
  | .cap .. => True
  | .edge .. => False

#print axioms other_side
#print axioms CutLaws.two
end
end Klein.Short
