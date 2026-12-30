import GRibbon
import GHTrace
/-! # The primitive length spectrum and intersections

Paths are parametrized on the real line. An index denotes a primitive
closed geodesic up to reversal, and a traversal is taken half-open.
The signed list counts transverse parameter pairs between distinct
geodesics. For self-returns and geodesic bigons the primitive power
of a nonidentity deck transformation bounds its displacement.
-/
namespace Klein.Primitive
open Pf Pf.Homology Short Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

abbrev L := List ℕ

structure Surface (l : ℕ → ℝ) where
  Point : Type
  path : ℕ → ℝ → Point
  period : ∀ i r, path i (r + l i) = path i r
  v : ℕ → Coordinates
  signs : ℕ → ℕ → List ℤ
  unit : ∀ i j, ∀ s ∈ signs i j, s = 1 ∨ s = -1
  self : ∀ i, signs i i = []
  count : ∀ i j, (signs i j).sum = intersection (v i) (v j)
  incidence : ∀ i j, i ≠ j → ((signs i j).length > 0 ↔ ∃ r s, path i r = path j s)

namespace Surface
variable {l : ℕ → ℝ} (a : Surface l)
def simple (i : ℕ) := Set.InjOn (a.path i) (Set.Ico 0 (l i))
def meet (i j : ℕ) := (a.signs i j).length
def track (i : ℕ) (x : a.Point) := ∃ r, a.path i r = x

theorem diagonal (i : ℕ) : a.meet i i = 0 := by simp [meet,a.self]

theorem reverse {i j : ℕ} (h : a.meet i j = 0) : a.meet j i = 0 := by
  by_cases e : i = j
  · subst j; exact h
  by_contra! pos
  obtain ⟨r,s,u⟩ := (a.incidence j i (Ne.symm e)).mp (Nat.pos_of_ne_zero pos)
  exact (Nat.ne_of_gt ((a.incidence i j e).mpr ⟨s,r,u.symm⟩)) h

theorem absolute {i j : ℕ} (le : a.meet i j ≤ 1) :
    (intersection (a.v i) (a.v j)).natAbs = a.meet i j := by
  rw [← a.count]
  have one := a.unit i j
  unfold meet at le ⊢
  cases h : a.signs i j with
  | nil => simp
  | cons c cs =>
    rw [h] at le one
    obtain rfl : cs = [] := by simpa using le
    rcases one c (by simp) with rfl|rfl <;> decide
end Surface

def Displaces (l : ℕ → ℝ) (w : ℝ) : Prop :=
  ∃ i n : ℕ, 1 ≤ n ∧ cosh (n*l i) ≤ w

variable {l : ℕ → ℝ} {w : ℝ} (sys : ∀ i, 3.92932 < l i) (sorted : Monotone l)
include sys sorted in
theorem Displaces.lower (h : Displaces l w) : cosh (l 0) ≤ w := by
  obtain ⟨i,n,hn,e⟩ := h
  have a : (1:ℝ) ≤ n := by exact_mod_cast hn
  have u := le_mul_of_one_le_left (show 0 ≤ l i by linarith only [sys i]) a
  exact (Circuit.mono (by linarith only [sys 0]) ((sorted (Nat.zero_le i)).trans u)).trans e

include sys sorted in
theorem Displaces.length {r : ℝ} (h : Displaces l (cosh r)) (p : 0 ≤ r) : l 0 ≤ r := by
  have u := h.lower sys sorted
  rwa [cosh_le_cosh,abs_of_nonneg (show 0 ≤ l 0 by linarith only [sys 0]),abs_of_nonneg p] at u

/-- Three lifted segments are evaluated in hyperboloid coordinates
from one origin. Their tangent vectors are u, v and -v. -/
structure Bigon (l : ℕ → ℝ) (p q : ℝ) where
  a : ℝ
  a' : ℝ
  b : ℝ
  c : ℝ
  lengths : 0 < a ∧ a ≤ a' ∧ a + a' = p ∧ 0 < b ∧ 0 < c ∧ b + c = q
  u : ℝ × ℝ
  v : ℝ × ℝ
  first : Displaces l (cosh a * cosh b -
    (sinh a*u.1*(sinh b*v.1) + sinh a*u.2*(sinh b*v.2)))
  second : Displaces l (cosh a * cosh c -
    (sinh a*u.1*(sinh c*(-v.1)) + sinh a*u.2*(sinh c*(-v.2))))

include sys sorted in
theorem Bigon.data {p q : ℝ} (b : Bigon l p q) : ArcData (l 0) p q := by
  obtain ⟨a,sm,e,h,k,s⟩ := b.lengths
  refine ⟨b.a,b.b,b.c,b.u.1*b.v.1+b.u.2*b.v.2,a.le,by linarith,h,k,s,?_,?_⟩
  · convert b.first.lower sys sorted using 1; ring
  · convert b.second.lower sys sorted using 1; ring

/-- Boundary labels count occurrences, so a loop in the dual graph
contributes two equal entries. -/
structure Piece where
  genus : ℕ
  cuffs : L

def Piece.info (p : Piece) := (p.genus,p.cuffs.length)

structure Pieces (v : ℕ → Coordinates) (rank : ℕ → ℕ) (c : L) where
  rows : List Piece
  stable : ∀ p ∈ rows, 3 ≤ 2*p.genus+p.cuffs.length
  circles : ((rows.map Piece.cuffs).flatten).Perm (c++c)
  euler : ((rows.map Piece.info).map deficit).sum = 4
  pairing : ∀ p ∈ rows, ∀ t, ((p.cuffs.map
    (fun i => intersection (v t) (v (rank i)))).sum) % 2 = 0

theorem Pieces.cut {v rank c} (p : Pieces v rank c) : Cut c.length := by
  refine ⟨p.rows.map Piece.info,?_,?_,p.euler⟩
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
    exact p.stable a ha
  · have h := p.circles.length_eq
    simpa [Piece.info,List.length_flatten,Function.comp_def,two_mul] using h

structure Topology (a : Surface l) where
  escape : ∀ b : ℝ, ∃ i, b ≤ l i
  loops : ∀ i ∈ family, ∀ r s, 0 ≤ r → r < s → s < l i → a.path i r = a.path i s →
    Displaces l (cosh (s-r)) ∧ Displaces l (cosh (l i - (s-r)))
  bigons : ∀ i ∈ family, ∀ j ∈ family, a.simple i → a.simple j →
    2 ≤ a.meet i j → Nonempty (Bigon l (l i) (l j))
  cut : ∀ rank : ℕ → ℕ, ∀ c : L, (c.map rank).Nodup →
    (∀ i ∈ c, a.simple (rank i)) → (∀ i ∈ c, ∀ j ∈ c, a.meet (rank i) (rank j) = 0) →
    Nonempty (Pieces a.v rank c)

namespace Topology
variable {a : Surface l} (t : Topology a)
include t sys sorted in
theorem split {i : ℕ} (hi : i ∈ family) (n : ¬ a.simple i) :
    ∃ x y, l 0 ≤ x ∧ l 0 ≤ y ∧ x + y = l i := by
  suffices h : ∃ r s, 0 ≤ r ∧ r < s ∧ s < l i ∧ a.path i r = a.path i s by
    obtain ⟨r,s,u,v,k,e⟩ := h
    obtain ⟨b,c⟩ := t.loops i hi r s u v k e
    exact ⟨s-r,l i-(s-r),b.length sys sorted (by linarith),
      c.length sys sorted (by linarith),by ring⟩
  unfold Surface.simple Set.InjOn at n
  push_neg at n
  obtain ⟨r,hr,s,hs,e,ne⟩ := n
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨r,s,hr.1,h,hs.2,e⟩
  · exact ⟨s,r,hs.1,h,hr.2,e.symm⟩

def curves (t : Topology a) (sys : ∀ i, 3.92932 < l i) (sorted : Monotone l) :
    CurveGeometry family a.v l (l 0) where
  simple := a.simple
  meet := a.meet
  split _ hi := t.split sys sorted hi
  twice i hi j hj si sj d := by
    obtain ⟨b⟩ := t.bigons i hi j hj si sj d
    exact b.data sys sorted
  count _ _ _ _ _ _ := a.absolute
  components all c sub nd dis := by
    obtain ⟨p⟩ := t.cut id c (by simpa) (fun i hi => all i (sub hi)) dis
    exact p.cut

#print axioms curves
end Topology
end
end Klein.Primitive
