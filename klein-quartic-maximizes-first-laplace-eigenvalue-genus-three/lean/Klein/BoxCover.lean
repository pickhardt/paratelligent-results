import BoxRoot

/-!
Closed cells, dual infeasibility, and soundness of a subdivision certificate.
Coordinates are unshifted. The rows act on displacements from a cell midpoint,
so their right sides omit the translations in cover.cpp.
-/
namespace Klein.Box
open Real Finset
noncomputable section
set_option maxHeartbeats 2400000

structure Cell where
  lo : Point
  hi : Point

namespace Cell
variable (b : Cell)
def inside (x : Point) := ∀ i, b.lo i ≤ x i ∧ x i ≤ b.hi i
def center : Point := fun i => (b.lo i+b.hi i)/2
def radius : Point := fun i => (b.hi i-b.lo i)/2
def delta (x : Point) : Point := fun i => x i-b.center i

theorem bound {x : Point} (h : b.inside x) (i : Fin 12) :
    |b.delta x i| ≤ b.radius i := by
  rw [abs_le]
  unfold delta center radius
  constructor <;> linarith only [(h i).1,(h i).2]

def left (j : Fin 12) (t : ℝ) : Cell := ⟨b.lo,Function.update b.hi j t⟩
def right (j : Fin 12) (t : ℝ) : Cell := ⟨Function.update b.lo j t,b.hi⟩

theorem split {x : Point} (h : b.inside x) (j : Fin 12) (t : ℝ) :
    (b.left j t).inside x ∨ (b.right j t).inside x := by
  rcases le_total (x j) t with l|r
  · left
    intro i
    refine ⟨(h i).1,?_⟩
    by_cases e : i = j
    · simpa [left,e] using l
    · simpa [left,e] using (h i).2
  · right
    intro i
    refine ⟨?_,(h i).2⟩
    by_cases e : i = j
    · simpa [right,e] using r
    · simpa [right,e] using (h i).1

def wall (j : Fin 12) : Row :=
  ⟨fun i => if i=j then 1 else 0,b.radius j⟩

inductive Source (x : Point) : Row → Prop where
  | wall (j : Fin 12) : Source x (b.wall j)
  | upper (v : Trace (b.delta x)) (h : v.finish ≤ cosh 2.095001) :
      Source x (v.upper (cosh 2.095001))
  | lower (v : Trace (b.delta x)) (h : cosh 1.964659 ≤ v.finish) :
      Source x (v.lower (cosh 1.964659) b.radius)

theorem Source.valid {x : Point} {row : Row} (p : b.Source x row) (h : b.inside x) :
    row.holds (b.delta x) := by
  cases p with
  | wall j => simpa [Cell.wall,Row.holds,dot] using (abs_le.mp (b.bound h j)).2
  | upper v hu => exact v.upper_valid hu
  | lower v hl => exact v.lower_valid (b.bound h) hl
end Cell

/-- Arbitrary nonnegative multipliers are allowed. The residual need not
vanish, because its support over the entire cell is charged in the test. -/
structure Dual (b : Cell) where
  n : ℕ
  row : ℕ → Row
  w : ℕ → ℝ
  nonnegative : ∀ i ∈ range n, 0 ≤ w i
  negative : (∑ i ∈ range n, w i * (row i).b) +
    support (combineRows n w (fun i => (row i).a)) b.radius < 0

theorem Dual.excludes {b : Cell} (d : Dual b) {x : Point} (h : b.inside x)
    (src : ∀ i ∈ range d.n, b.Source x (d.row i)) : False := by
  have s := (abs_le.mp (support_bound
    (combineRows d.n d.w (fun i => (d.row i).a)) (b.bound h))).1
  rw [dot_combine] at s
  have k := s.trans (sum_le_sum (fun i hi =>
    mul_le_mul_of_nonneg_left (Cell.Source.valid b (src i hi) h) (d.nonnegative i hi)))
  linarith only [k,d.negative]

def root (c : Point) : Cell :=
  ⟨fun i => c i - if i.val < 6 then 0.00332 else 6,
   fun i => c i + if i.val < 6 then 0.128 else 6⟩

def Rough (x c : Point) := ∀ i : Fin 12,
  if i.val < 6 then Cuff (x i) ∧ 1.96797 ≤ c i ∧ c i ≤ 1.96798
  else |x i| ≤ 5.5 ∧ 0 ≤ c i ∧ c i ≤ 0.5

theorem Rough.inside {x c : Point} (h : Rough x c) : (root c).inside x := by
  intro i
  have f := h i
  by_cases e : i.val < 6
  · simp only [root,e,if_true,Cuff] at f ⊢
    rcases f with ⟨⟨l,u⟩,p,q⟩
    constructor <;> linarith
  · simp only [root,e,if_false] at f ⊢
    obtain ⟨a,p,q⟩ := f
    obtain ⟨l,u⟩ := abs_le.mp a
    constructor <;> linarith

def goalRadius (i : Fin 12) : ℝ := if i.val < 6 then 0.0299 else 0.0499
def Target (c : Point) (b : Cell) := ∀ i, c i-goalRadius i ≤ b.lo i ∧ b.hi i ≤ c i+goalRadius i

/-- One tree can be used for every admissible point with the same missing pair.
The split is allowed at any real value, including a rounded midpoint. -/
inductive Cover (P : Point → Prop) (c : Point) : Cell → Prop where
  | accept (b : Cell) (h : Target c b) : Cover P c b
  | reject (b : Cell) (d : Dual b)
      (src : ∀ x, P x → b.inside x → ∀ i ∈ range d.n, b.Source x (d.row i)) : Cover P c b
  | split (b : Cell) (j : Fin 12) (t : ℝ)
      (left : Cover P c (b.left j t)) (right : Cover P c (b.right j t)) : Cover P c b

theorem Cover.sound {P : Point → Prop} {c x : Point} {b : Cell}
    (tree : Cover P c b) (p : P x) (h : b.inside x) : ∀ i, |x i-c i| ≤ goalRadius i := by
  induction tree with
  | accept b t =>
    intro i
    rw [abs_le]
    constructor <;> linarith only [(t i).1,(t i).2,(h i).1,(h i).2]
  | reject b d src => exact (d.excludes h (src x p h)).elim
  | split b j t _ _ ih₁ ih₂ => exact (b.split h j t).elim ih₁ ih₂

def Close (x c : Point) := ∀ i : Fin 12,
  |x i-c i| ≤ if i.val < 6 then 0.030 else 0.050

/-- The outstanding geometric and finite certificate inputs, kept separate
from the desired enclosure. The second center is the exact symmetric point. -/
def Region (x c : Point) : Prop :=
  ∃ (P : Point → Prop) (b : Point), P x ∧ Rough x b ∧
    (∀ i, |b i-c i| ≤ 0.00000004) ∧ Cover P b (root b)

theorem Region.close {x c : Point} (h : Region x c) : Close x c := by
  obtain ⟨P,b,p,f,e,t⟩ := h
  intro i
  have k := (abs_sub_le (x i) (b i) (c i)).trans
    (add_le_add (t.sound p f.inside i) (e i))
  exact k.trans (by unfold goalRadius; split <;> norm_num)

#print axioms Dual.excludes
#print axioms Cover.sound
#print axioms Region.close
end
end Klein.Box
