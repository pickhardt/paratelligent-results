import JAxis
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Ordered deck translates at a crossing

Lift the evaluation point once. Each sheet then corresponds to a
geodesic in the Klein disk. An ordered pair determines the downstairs
labels, its crossing point, and hence the deck translate. -/
namespace Klein.Spline
open MeasureTheory Real Finset Torus
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option maxRecDepth 35000

namespace Deck
abbrev Tag := Fin 3 × Bool
abbrev Label := (_ : Tag) × ℕ

def start (i : Fin 3) : Fin 3 := if i=0 then 1 else 0
def stop (i : Fin 3) : Fin 3 := if i=2 then 1 else 2
def names (p : Tag) : Fin 3 × Fin 3 :=
  if p.2 then (stop p.1,start p.1) else (start p.1,stop p.1)

theorem separate : ∀ p, (names p).1 ≠ (names p).2 := by decide
theorem identify : ∀ p q, names p = names q → p = q := by decide

structure Chord where
  a : ℝ
  b : ℝ
  c : ℝ
def Chord.onLine (l : Chord) (x : ℝ × ℝ) := l.a*x.1+l.b*x.2=l.c

theorem unique {l k : Chord} {x y : ℝ × ℝ} (h : l.a*k.b ≠ k.a*l.b)
    (u : l.onLine x) (v : k.onLine x) (w : l.onLine y) (z : k.onLine y) : x = y := by
  unfold Chord.onLine at *
  apply Prod.ext
  · apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination k.b*u - l.b*v - k.b*w + l.b*z
  · apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination l.a*v - k.a*u - l.a*z + k.a*w

structure Lifts where
  chord : ℕ → Chord
  color : ℕ → Fin 3
  point : Tag → ℕ → ℝ × ℝ
  free : ∀ i, Function.Injective (point i)
  first : Tag → ℕ → ℕ
  second : Tag → ℕ → ℕ
  labels : ∀ i n, (color (first i n),color (second i n)) = names i
  incidence : ∀ i n, (chord (first i n)).onLine (point i n) ∧
    (chord (second i n)).onLine (point i n)
  transverse : ∀ i n, (chord (first i n)).a*(chord (second i n)).b ≠
    (chord (second i n)).a*(chord (first i n)).b
  active : Finset ℕ
  retain : Tag → Finset ℕ
  sheets : ∀ i, ∀ n ∈ retain i, first i n ∈ active ∧ second i n ∈ active
  index : ℕ → ℕ
  arg : ℕ → ℝ
  cell : ∀ i ∈ active, index i ∈ range 15 ∧ arg i ∈ Set.Icc (0:ℝ) 1

namespace Lifts
variable (a : Lifts)
def key (u : Label) : ℕ × ℕ := (a.first u.1 u.2,a.second u.1 u.2)

theorem key_inj : Function.Injective a.key := by
  rintro ⟨i,n⟩ ⟨j,m⟩ e
  change (a.first i n,a.second i n) = (a.first j m,a.second j m) at e
  obtain ⟨f,s⟩ := Prod.mk.inj e
  have l := a.labels i n
  rw [f,s,a.labels] at l
  obtain rfl := identify _ _ l
  have u := a.incidence j n
  rw [f,s] at u
  have v := a.incidence j m
  obtain rfl := a.free j (unique (a.transverse j m) u.1 u.2 v.1 v.2)
  rfl

def edges := (univ.sigma a.retain).map ⟨a.key,a.key_inj⟩

theorem legal (p : ℕ × ℕ) (hp : p ∈ a.edges) :
    p.1 ∈ a.active ∧ p.2 ∈ a.active ∧ p.1 ≠ p.2 := by
  obtain ⟨⟨i,n⟩,hn,rfl⟩ := mem_map.mp hp
  have h := a.sheets i n (mem_sigma.mp hn).2
  refine ⟨h.1,h.2,?_⟩
  change a.first i n ≠ a.second i n
  intro v
  apply separate i
  rw [← a.labels i n,v]

def eval (f : Field) (n : ℕ) := f (a.index n) (a.arg n)

def orbit (f g : Field) (i : Tag) :=
  ∑ n ∈ a.retain i, a.eval f (a.first i n) * a.eval g (a.second i n)

end Lifts

variable {X : Type}
def sheets (d : X → Lifts) : Sheets X where
  active x := (d x).active
  edges x := (d x).edges
  index x := (d x).index
  arg x := (d x).arg
  cell x := (d x).cell
  distinct x := (d x).legal

theorem partition (d : X → Lifts) (f g : Field) (x : X) :
    (sheets d).off f g x = ∑ i : Tag, (d x).orbit f g i := by
  unfold Sheets.off
  dsimp only [sheets,Lifts.edges]
  rw [sum_map,sum_sigma]
  rfl

#print axioms Lifts.key_inj
#print axioms partition
end Deck
end
end Klein.Spline
