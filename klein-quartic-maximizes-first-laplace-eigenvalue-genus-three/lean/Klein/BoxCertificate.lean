import BoxLinks
/-! A version of the subdivision certificate with no assumptions about the
soundness of any individual row. Each leaf gives row names, weights, and
one strict numerical inequality. A single chart is fixed throughout the tree. -/
namespace Klein.Box
open Real Finset
noncomputable section
set_option maxHeartbeats 2400000

structure Word where
  n : ℕ
  ne : 0 < n
  term : ℕ → Route

namespace Word
variable (t : Word) {b : Cell} {x : Point}

def value (z : Point) := ∑ i ∈ range t.n, exp ((t.term i).value z)
def v (b : Cell) (i : ℕ) := (t.term i).grad b.center
def spread (b : Cell) (i : ℕ) := support (t.v b i) b.radius
def weight (b : Cell) (i : ℕ) := exp ((t.term i).value b.center)
def scale (b : Cell) (i : ℕ) := t.weight b i * exp ((t.term i).remainder b.radius)

def upper (b : Cell) : Row :=
  ⟨combineRows t.n (t.weight b) (t.v b), t.value b.center*log (cosh 2.095001/t.value b.center)⟩

def lower (b : Cell) : Row :=
  ⟨combineRows t.n (fun i => -(t.scale b i * (sinh (t.spread b i) / t.spread b i))) (t.v b),
    (∑ i ∈ range t.n, t.scale b i * cosh (t.spread b i)) - cosh 1.964659⟩

def trace (s : Segment b x) : Trace (b.delta x) :=
  ⟨t.n,t.ne,fun i => (t.term i).exponent s,t.v b,fun i _ => (t.term i).derivative s⟩

theorem finish (s : Segment b x) : (t.trace s).finish = t.value x := by
  simp only [trace,Trace.finish,Route.finish,value]

theorem upper_source (s : Segment b x) (h : t.value x ≤ cosh 2.095001) :
    b.Source x (t.upper b) := by
  have e : (t.trace s).upper (cosh 2.095001) = t.upper b := by
    have z : (t.trace s).z = t.weight b := by
      funext i
      simp only [trace,Trace.z,Route.start,weight]
    unfold Trace.upper
    rw [z]
    simp only [trace,Trace.start,Trace.z,Route.start,upper,weight,value]
  rw [← e]
  exact Cell.Source.upper _ ((t.finish s).trans_le h)

theorem lower_source (s : Segment b x) (h : cosh 1.964659 ≤ t.value x) :
    b.Source x (t.lower b) := by
  have e : (t.trace s).lower (cosh 1.964659) b.radius = t.lower b := by
    simp only [trace,Trace.lower,Trace.scale,Trace.z,Trace.spread,Route.start,Route.error,
      lower,scale,weight,spread]
  rw [← e]
  exact Cell.Source.lower _ (h.trans_eq (t.finish s).symm)
end Word

/-- Twelve triangles followed by three quadrilaterals. All lower rows remain
available regardless of which two of the triangles are omitted. -/
structure Chart where
  word : Fin 15 → Word
  first : Fin 12
  second : Fin 12
  different : first ≠ second

namespace Chart
variable (a : Chart)
def retained (i : Fin 15) := i.val ≠ a.first.val ∧ i.val ≠ a.second.val
def admissible (x : Point) := ∀ i, cosh 1.964659 ≤ (a.word i).value x ∧
  (a.retained i → (a.word i).value x ≤ cosh 2.095001)

inductive Index where
  | wall (i : Fin 12)
  | upper (i : Fin 15) (p : a.retained i)
  | lower (i : Fin 15)

def row (b : Cell) : a.Index → Row
  | .wall i => b.wall i
  | .upper i _ => (a.word i).upper b
  | .lower i => (a.word i).lower b

theorem source {b : Cell} {x : Point} (g : b.guarded) (p : a.admissible x) (h : b.inside x)
    (j : a.Index) : b.Source x (a.row b j) := by
  cases j with
  | wall i => exact Cell.Source.wall _
  | upper i r => exact (a.word i).upper_source ⟨g,h⟩ ((p i).2 r)
  | lower i => exact (a.word i).lower_source ⟨g,h⟩ (p i).1

structure Leaf (b : Cell) where
  n : ℕ
  index : ℕ → a.Index
  w : ℕ → ℝ
  nonnegative : ∀ i ∈ range n, 0 ≤ w i
  negative : (∑ i ∈ range n, w i * (a.row b (index i)).b) +
    support (combineRows n w (fun i => (a.row b (index i)).a)) b.radius < 0

inductive Tree (c : Point) : Cell → Prop where
  | accept (b : Cell) (h : Target c b) : Tree c b
  | reject (b : Cell) (d : a.Leaf b) (g : b.guarded) : Tree c b
  | split (b : Cell) (j : Fin 12) (t : ℝ)
      (left : Tree c (b.left j t)) (right : Tree c (b.right j t)) : Tree c b

theorem cover {c : Point} {b : Cell} (t : a.Tree c b) : Cover a.admissible c b := by
  induction t with
  | accept b h => exact .accept b h
  | reject b d g =>
    let v : Dual b := ⟨d.n,fun i => a.row b (d.index i),d.w,d.nonnegative,d.negative⟩
    exact .reject b v (fun _ p h i _ => a.source g p h (d.index i))
  | split b j t _ _ ih₁ ih₂ => exact .split b j t ih₁ ih₂

theorem region {x c u : Point} (p : a.admissible x) (r : Rough x u)
    (rounding : ∀ i, |u i-c i| ≤ 0.00000004) (cert : a.Tree u (root u)) :
    Region x c := ⟨a.admissible,u,p,r,rounding,a.cover cert⟩

theorem close {x c u : Point} (p : a.admissible x) (r : Rough x u)
    (rounding : ∀ i, |u i-c i| ≤ 0.00000004) (cert : a.Tree u (root u)) :
    Close x c := (a.region p r rounding cert).close
end Chart

#print axioms Chart.close
end
end Klein.Box
