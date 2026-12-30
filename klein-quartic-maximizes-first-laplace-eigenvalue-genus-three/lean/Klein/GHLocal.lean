import FourteenRankBits
import GHDiamond
import GHTriangle

/-! # Short-curve geometry before the binary graph

All geometric conditions use the actual curve indices and the six
integral homology coordinates. A single law for a null mod-two cut
handles both a separating curve and a disjoint homologous pair.
-/
namespace Klein
open Pf Pf.Homology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 15000

namespace Short
abbrev family := List.range 19

def Handle (torus : ℕ → ℕ → ℕ → Prop) (i j k : ℕ) : Prop :=
  ∃ a b c, a < b ∧ b < c ∧ c < 19 ∧ List.Perm [i,j,k] [a,b,c] ∧ torus a b c

theorem noHandle {torus : ℕ → ℕ → ℕ → Prop} (h : Free torus) (i j k : ℕ) :
    ¬ Handle torus i j k := by
  rintro ⟨a,b,c,ab,bc,bound,_,e⟩
  exact h a b c ab bc bound e

def Null (v : ℕ → Coordinates) (t : List ℕ) : Prop :=
  ∀ a, (t.map (fun i => v i a)).sum % 2 = 0

structure Bounds (l : ℕ → ℝ) : Prop where
  lower : ∀ i, 3.92932 < l i
  sorted : Monotone l
  last : l 18 < 4.19

theorem Bounds.short {l : ℕ → ℝ} (h : Bounds l) {i : ℕ} (hi : i ∈ family) : l i < 4.19 :=
  (h.sorted (show i ≤ 18 by have := List.mem_range.mp hi;omega)).trans_lt h.last
end Short

open Short

structure ShortGeometry (lam : ℝ) (l : ℕ → ℝ) (torus : ℕ → ℕ → ℕ → Prop) where
  v : ℕ → Coordinates
  curves : CurveGeometry family v l (l 0)
  cut : ∀ t : List ℕ, t ⊆ family → t.Nodup → 1 ≤ t.length → t.length ≤ 2 →
    (∀ i ∈ t, curves.simple i) → (∀ i ∈ t, ∀ j ∈ t, curves.meet i j = 0) →
    Null v t → Collar.NormalCut lam (t.map l).sum t.length
  plane : ℕ → ℕ → Plane curves.meet
  triples : ∀ i ∈ family, ∀ j ∈ family, ∀ k ∈ family,
    curves.simple i → curves.simple j → curves.simple k →
    curves.meet i j = 1 → curves.meet k i = 1 → curves.meet k j = 1 →
    Neighborhood lam (l 0) (l i + l j + l k) (Handle torus i j k)
      (Null v [i,j,k])
      (Nonempty (Chord (plane i j) k (intersection (v k) (v i)) (intersection (v k) (v j))))

namespace ShortGeometry
variable {lam : ℝ} {l : ℕ → ℝ} {torus : ℕ → ℕ → ℕ → Prop}
    (g : ShortGeometry lam l torus) (h : Bounds l)

def label := Pf.Homology.label g.v
def matrix := Pf.Homology.matrix family g.v

include h

theorem simple : ∀ i ∈ family, g.curves.simple i :=
  g.curves.embedded (h.lower 0).le (fun _ hi => by linarith only [h.short hi])

theorem small : ∀ i ∈ family, ∀ j ∈ family, g.curves.meet i j ≤ 1 :=
  g.curves.small (h.lower 0).le (fun _ hi => by linarith only [h.short hi])

theorem count : ∀ i ∈ family, ∀ j ∈ family,
    (intersection (g.v i) (g.v j)).natAbs = g.curves.meet i j :=
  g.curves.absolute (h.lower 0).le (fun _ hi => by linarith only [h.short hi])

theorem blank {i j : ℕ} (hi : i ∈ family) (hj : j ∈ family)
    (e : cross (g.label i) (g.label j) = false) : g.curves.meet i j = 0 :=
  (curve_cross (g.count h _ hi _ hj) (g.small h _ hi _ hj)).mp e

theorem once {i j : ℕ} (hi : i ∈ family) (hj : j ∈ family)
    (e : cross (g.label i) (g.label j) = true) : g.curves.meet i j = 1 := by
  have n : g.curves.meet i j ≠ 0 := by
    intro z
    have k : cross (g.label i) (g.label j) = false :=
      (curve_cross (g.count h _ hi _ hj) (g.small h _ hi _ hj)).mpr z
    simp [e] at k
  have le := g.small h _ hi _ hj
  omega

theorem separating {i : ℕ} (hi : i ∈ family) (zero : g.label i = 0) :
    Collar.Cut lam (l i) 1 := by
  have s : [i] ⊆ family := by simpa using hi
  have a := g.cut [i] s (by simp) (by simp) (by simp)
    (fun _ m => g.simple h _ (s m))
    (by simpa using g.blank h hi hi (Witt.crossSelf _))
    (by simpa [Null] using (zero_iff (g.v i)).mp zero)
  simpa using a.trial (by simp)

theorem homologous {i j : ℕ} (hi : i ∈ family) (hj : j ∈ family)
    (ne : i ≠ j) (same : g.label i = g.label j) : Collar.Cut lam (l i+l j) 2 := by
  have s : [i,j] ⊆ family := by simp [hi,hj]
  have no : ∀ a ∈ [i,j], ∀ b ∈ [i,j], g.curves.meet a b = 0 := by
    intro a ha b hb
    apply g.blank h (s ha) (s hb)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [same,Witt.crossSelf]
  have z : Null g.v [i,j] := by
    intro a
    have m := (equal_iff (g.v i) (g.v j)).mp same a
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    omega
  have r := g.cut [i,j] s (by simp [ne]) (by simp) (by simp)
    (fun _ m => g.simple h _ (s m)) no z
  simpa using r.trial (by simp)

#print axioms separating
#print axioms homologous
end ShortGeometry
end
end Klein
