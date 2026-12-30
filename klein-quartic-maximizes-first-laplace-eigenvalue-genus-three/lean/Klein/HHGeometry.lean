import HHNormal
import HHDevelop

/-! # From the primitive spectrum to short-curve geometry -/
namespace Klein.Primitive
open Pf Pf.Homology Short Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

variable {l : ℕ → ℝ} {a : Surface l} {lam : ℝ} {torus : ℕ → ℕ → ℕ → Prop}

structure Splitting (l : ℕ → ℝ) (i : ℕ) where
  left : ℕ
  right : ℕ
  euler : (2*left - 1) + (2*right - 1) = 4
  first : left = 1 → Nonempty (PrimitivePairs l (l i))
  second : right = 1 → Nonempty (PrimitivePairs l (l i))

structure Cuts (a : Surface l) (F : Weak lam a.Point) where
  split : ∀ i, a.simple i → (∀ t, a.v i t % 2 = 0) → Nonempty (Splitting l i)
  polar : ∀ t : L, t.Nodup → 1 ≤ t.length → t.length ≤ 2 →
    (∀ i ∈ t, a.simple i) → (∀ i ∈ t, ∀ j ∈ t, a.meet i j = 0) → Null a.v t →
    ∃ p q : Polar F t.length (t.map l).sum, ∀ x, p.radius x = 0 ∨ q.radius x = 0

theorem Cuts.laws {F : Weak lam a.Point} (u : Cuts a F) (top : Topology a)
    (sys : ∀ i, 3.92932 < l i) (sorted : Monotone l) :
    CutLaws lam l a.v a.simple a.meet := by
  refine ⟨fun i _ => a.diagonal i,fun _ _ _ _ => a.reverse,?_,?_⟩
  · intro i hi z
    obtain ⟨b⟩ := u.split i hi z
    have m (r : PrimitivePairs l (l i)) := r.markings (by linarith only [sys 0]) sorted top.escape
    exact ⟨Sides.ofMarkings b.left b.right b.euler
      (fun x => (b.first x).map m) (fun y => (b.second y).map m)⟩
  · intro t nd lo hi s d z
    obtain ⟨p,q,h⟩ := u.polar t nd lo hi s d z
    exact p.glue q h

/-- A one-holed torus carrying the three given geodesics. -/
structure Carrier (torus : ℕ → ℕ → ℕ → Prop) (i j k : ℕ) where
  contains : ℕ → Prop
  covers : ∀ u ∈ [i,j,k], contains u
  records : ∀ x y z, x < y → y < z → z < 19 →
    contains x → contains y → contains z → torus x y z

theorem Carrier.handle {i j k : ℕ} (u : Carrier torus i j k)
    (hi : i ∈ family) (hj : j ∈ family) (hk : k ∈ family)
    (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) : Handle torus i j k := by
  have nd : [i,j,k].Nodup := by simp [ij,Ne.symm ki,Ne.symm kj]
  have m : ∀ x ∈ [i,j,k], x < 19 := by
    simp [List.mem_range.mp hi,List.mem_range.mp hj,List.mem_range.mp hk]
  have p := List.mergeSort_perm [i,j,k] (fun x y => decide (x ≤ y))
  have h := List.sorted_mergeSort (le := fun x y : ℕ => decide (x ≤ y))
    (by intro x y z; simp; omega) (by intro x y; simp; omega) [i,j,k]
  revert h p
  generalize List.mergeSort [i,j,k] _ = r
  intro p h
  have len : r.length = 3 := p.length_eq
  match r with
  | [x,y,z] =>
    have no := p.nodup_iff.mpr nd
    simp at no h
    have xy : x < y := by omega
    have yz : y < z := by omega
    have z' := m z (p.mem_iff.mp (by simp))
    exact ⟨x,y,z,xy,yz,z',p.symm,u.records _ _ _ xy yz z'
      (u.covers _ (p.mem_iff.mp (by simp))) (u.covers _ (p.mem_iff.mp (by simp)))
      (u.covers _ (p.mem_iff.mp (by simp)))⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at len

/-- The two triangular faces use complementary arcs on every carrier.
The hexagonal circuit traverses all six arcs. Their common edge class
is used modulo two. The first triangle may collapse at concurrence. -/
structure Triple (D : PolygonLaw a) (c : Chart a) (torus : ℕ → ℕ → ℕ → Prop)
    (i j k : ℕ) where
  r : ℝ
  s : ℝ
  t : ℝ
  arcs : 0 ≤ r ∧ r ≤ l i ∧ 0 ≤ s ∧ s ≤ l j ∧ 0 ≤ t ∧ t ≤ l k
  β : ℝ
  angle : 0 ≤ β
  x : Coordinates
  left : Triangle D (r+s+t) β x
  right : Triangle D ((l i-r)+(l j-s)+(l k-t)) β
    ((fun w => a.v i w+a.v j w+a.v k w) - x)
  double : left.index = none → right.index = none → Nonempty (Carrier torus i j k)
  develop : (left.index = none ∨ right.index = none) → Nonempty (Chart.Line c i j k)
  hexagon : ∀ m n, left.index = some m → right.index = some n →
    ∃ h : Six D (l i + l j + l k) β (fun w => a.v i w+a.v j w+a.v k w),
      h.diskCase → m ≠ n ∧ ∀ r s, a.path m r ≠ a.path n s

structure Geometry (lam : ℝ) (l : ℕ → ℝ) (torus : ℕ → ℕ → ℕ → Prop) where
  surface : Surface l
  top : Topology surface
  form : Weak lam surface.Point
  cuts : Cuts surface form
  chart : ℕ → ℕ → Chart surface
  polygons : PolygonLaw surface
  neighborhoods : ∀ i ∈ family, ∀ j ∈ family, ∀ k ∈ family,
    surface.simple i → surface.simple j → surface.simple k →
    surface.meet i j = 1 → surface.meet k i = 1 → surface.meet k j = 1 →
    Nonempty (Triple polygons (chart i j) torus i j k)

namespace Geometry
variable (a : Geometry lam l torus)
def label := Pf.Homology.label a.surface.v

def ribbon (sys : ∀ i, 3.92932 < l i) (sorted : Monotone l) : RibbonGeometry lam l torus where
  v := a.surface.v
  curves := a.top.curves sys sorted
  cuts := a.cuts.laws a.top sys sorted
  plane i j := (a.chart i j).plane
  triples i hi j hj k hk si sj sk ij ki kj := by
    obtain ⟨u⟩ := a.neighborhoods i hi j hj k hk si sj sk ij ki kj
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := u.arcs
    refine ⟨⟨u.β,u.angle,_,_,by linarith only [h1,h3,h5],by linarith only [h2,h4,h6],
      by ring,u.x,u.left.face,u.right.face,?_,?_,?_⟩⟩
    · intro l r
      obtain ⟨p⟩ := u.double l r
      have ne (m n : ℕ) (e : a.surface.meet m n = 1) : m ≠ n := by
        rintro rfl
        rw [a.surface.diagonal] at e
        contradiction
      exact p.handle hi hj hk (ne i j ij) (ne k i ki) (ne k j kj)
    · intro e
      exact (u.develop e).map Chart.Line.chord
    · intro m n e f
      obtain ⟨h,z⟩ := u.hexagon m n e f
      obtain ⟨b,w⟩ := h.read
      refine ⟨b,fun cap => ?_⟩
      obtain ⟨ne,away⟩ := z (w cap)
      refine ⟨ne,?_⟩
      by_contra! p
      obtain ⟨r,s,t⟩ := (a.surface.incidence m n ne).mp (Nat.pos_of_ne_zero p)
      exact away r s t

#print axioms ribbon
end Geometry
end
end Klein.Primitive
