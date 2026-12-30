import GHBoundary

/-! # The three circuits of a regular neighborhood

The two triangular circuits partition the six arcs of the three curves.
Thus their mod-two classes sum to the class of the original triple,
which is also the class of the hexagon. We use separate boundary facts
and this partition to derive the alternatives needed for the estimates.
-/
namespace Klein.Short
open Pf.Homology Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000

/-- The data used for one ordered triple of curves. At a concurrence
one triangular circuit collapses to the common intersection, and no
hexagonal estimate is needed. When both triangles are essential, a
capped hexagon leaves two disjoint, nonparallel boundary components. -/
structure Ribbon (l : ℕ → ℝ) (v : ℕ → Coordinates)
    (simple : ℕ → Prop) (meet : ℕ → ℕ → ℕ) (P : ℝ) (z : Coordinates)
    (torus lifts : Prop) where
  β : ℝ
  angle : 0 ≤ β
  p : ℝ
  q : ℝ
  hp : 0 ≤ p
  hq : 0 ≤ q
  total : p + q = P
  x : Coordinates
  left : Face l v simple β p x
  right : Face l v simple β q (z - x)
  handle : left.index = none → right.index = none → torus
  lifts_cap : (left.index = none ∨ right.index = none) → lifts
  hex : ∀ m n, left.index = some m → right.index = some n →
    ∃ b : Hexagon l P β z, b.capped → m ≠ n ∧ meet m n = 0

namespace Ribbon
variable {lam : ℝ} {l : ℕ → ℝ} {v : ℕ → Coordinates}
    {simple : ℕ → Prop} {meet : ℕ → ℕ → ℕ} {P : ℝ} {z : Coordinates}
    {torus lifts : Prop} (a : Ribbon l v simple meet P z torus lifts)
    (c : CutLaws lam l v simple meet) (sorted : Monotone l)

include a c sorted in
theorem outcome : Neighborhood lam (l 0) P torus (∀ t, z t % 2 = 0) lifts := by
  have sy (n : ℕ) := sorted (Nat.zero_le n)
  cases e : a.left.index with
  | none =>
    cases f : a.right.index with
    | none => exact .handle (a.handle e f)
    | some n =>
      refine .triangleDisk (l n) a.q a.β a.angle (a.left.cap e).1 a.hq
        (by linarith only [a.total,a.hp]) (sy n) (a.right.edge n f).2.2 ?_
        (a.lifts_cap (Or.inl e))
      intro dep
      apply other_side c a.left a.right e f
      intro t
      simp only [Pi.sub_apply]
      have h := dep t
      omega
  | some m =>
    cases f : a.right.index with
    | none =>
      refine .triangleDisk (l m) a.p a.β a.angle (a.right.cap f).1 a.hp
        (by linarith only [a.total,a.hq]) (sy m) (a.left.edge m e).2.2 ?_
        (a.lifts_cap (Or.inr f))
      intro dep
      apply other_side c a.right a.left f e
      intro t
      simp only [Pi.sub_apply]
      have h := dep t
      omega
    | some n =>
      have A := a.left.edge m e
      have B := a.right.edge n f
      let tri : Triangles (l 0) P :=
        ⟨l m,l n,a.p,a.q,a.β,a.angle,a.hp,a.hq,a.total,sy m,sy n,A.2.2,B.2.2⟩
      obtain ⟨b,opposite⟩ := a.hex m n e f
      cases b with
      | edge j ann => exact .essential tri (l j) (sy j) ann
      | cap θ _ null pos reg maximal =>
        obtain ⟨ne,d⟩ := opposite trivial
        refine .hexDisk tri θ pos reg maximal (c.two A.1 B.1 ne d ?_)
        intro t
        have p := A.2.1 t
        have q := B.2.1 t
        rw [Pi.sub_apply] at q
        have u := null t
        omega

#print axioms outcome
end Ribbon
end
end Klein.Short
