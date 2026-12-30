import IntegralInterval
import Mathlib.Algebra.BigOperators.Fin

/-!
The coefficients and formulas of the ten densities are represented by a straight-line
program. Each instruction appends a real number to the register array. This module
compares that exact real semantics to the fixed-point implementation, for every
program and arbitrary rational nodes and weights.
-/
namespace Bolza.Cub
open Gauss
set_option maxHeartbeats 3000000

inductive Op where
  | const : ℤ → Op
  | add : ℕ → ℕ → Op
  | mul : ℕ → ℕ → Op
  | neg : ℕ → Op
  | inv : ℕ → Op
  | sqrt : ℕ → Op
  | geom : ℕ → Op

structure Program where
  setup : List Op
  code : List Op
  out : List ℕ

noncomputable def readR (a : Array ℝ) (i : ℕ) : ℝ := a[i]?.getD 0
def readB (a : Array Box) (i : ℕ) : Box := a[i]?.getD .all

noncomputable def actR (a : Array ℝ) (op : Op) : ℝ :=
  match op with
  | .const n => n/(den:ℝ)
  | .add i j => readR a i + readR a j
  | .mul i j => readR a i * readR a j
  | .neg i => -readR a i
  | .inv i => (readR a i)⁻¹
  | .sqrt i => Real.sqrt (readR a i)
  | .geom i => (1+readR a i)⁻¹

def actB (a : Array Box) (op : Op) : Box :=
  match op with
  | .const n => .point n
  | .add i j => .plus (readB a i) (readB a j)
  | .mul i j => .times (readB a i) (readB a j)
  | .neg i => .neg (readB a i)
  | .inv i => .inv (readB a i)
  | .sqrt i => .root (readB a i)
  | .geom i => .inv (.plus (.point den) (readB a i))

noncomputable def runR (ops : List Op) (a : Array ℝ) :=
  ops.foldl (fun b op => b.push (actR b op)) a
def runB (ops : List Op) (a : Array Box) :=
  ops.foldl (fun b op => b.push (actB b op)) a

structure Covered (a : Array ℝ) (b : Array Box) : Prop where
  equal : a.size = b.size
  get : ∀ i, Box.Holds (readR a i) (readB b i)

variable {a : Array ℝ} {b : Array Box}

theorem Covered.push (h : Covered a b) {x : ℝ} {u : Box} (e : Box.Holds x u) :
    Covered (a.push x) (b.push u) := by
  refine ⟨by simp [h.equal],?_⟩
  intro i
  simp only [readR,readB,Array.getElem?_push,h.equal]
  split
  · exact e
  · exact h.get i

theorem Covered.act (h : Covered a b) (op : Op) : Box.Holds (actR a op) (actB b op) := by
  cases op with
  | const n => exact Box.atPoint n
  | add i j => exact Box.add (h.get i) (h.get j)
  | mul i j => exact Box.mul (h.get i) (h.get j)
  | neg i => exact Box.negative (h.get i)
  | inv i => exact Box.inverse (h.get i)
  | sqrt i => exact Box.sqrt (h.get i)
  | geom i =>
    have one : Box.Holds 1 (.point den) := by
      simpa only [div_self Box.dp.ne'] using Box.atPoint den
    exact Box.inverse (Box.add one (h.get i))

theorem Covered.run (h : Covered a b) (ops : List Op) : Covered (runR ops a) (runB ops b) := by
  induction ops generalizing a b with
  | nil => exact h
  | cons op ops ih => exact ih (h.push (h.act op))

theorem empty : Covered #[] #[] := by
  refine ⟨rfl,fun i => ?_⟩
  simp [readB,Box.Holds]

def read (xs : List ℤ) (i : ℕ) : ℤ := xs[i]!
noncomputable def val (xs : List ℤ) (i : ℕ) := read xs i / (den:ℝ)
noncomputable def Program.density (p : Program) (k : ℕ) (x y : ℝ) : ℝ :=
  readR (runR p.code (((runR p.setup #[]).push x).push y)) (p.out[k]?.getD 0)

def Program.cell (p : Program) (setup : Array Box) (x y : Box) : List Box :=
  let v := runB p.code ((setup.push x).push y)
  p.out.map (readB v)

def Program.table (p : Program) : List (List (List Box)) :=
  let base := runB p.setup #[]
  (List.range 80).map (fun i => (List.range 80).map (fun j =>
    p.cell base (.point (read nodeN i)) (.point (read nodeN j))))

def entry (t : List (List (List Box))) (k i j : ℕ) : Box :=
  (((t[i]?.getD [])[j]?.getD [])[k]?.getD .all)

theorem cell_ok (p : Program) {x y : ℝ} {u v : Box} (hx : Box.Holds x u)
    (hy : Box.Holds y v) (k : ℕ) :
    Box.Holds (p.density k x y) ((p.cell (runB p.setup #[]) u v)[k]?.getD .all) := by
  have h := (((empty.run p.setup).push hx).push hy).run p.code
  unfold Program.density Program.cell
  rw [List.getElem?_map]
  cases p.out[k]? with
  | none => trivial
  | some i => exact h.get i

theorem table_ok (p : Program) (k : ℕ) (i j : Fin 80) :
    Box.Holds (p.density k (val nodeN i) (val nodeN j)) (entry p.table k i j) := by
  simp [entry,Program.table,i.isLt,j.isLt,List.getElem?_range]
  exact cell_ok _ (Box.atPoint _) (Box.atPoint _) _

def weighted (f : ℕ → Box) : ℕ → Box
  | 0 => .point 0
  | n+1 => .plus (weighted f n) (.times (.point (read weightN n)) (f n))

theorem weighted_ok {f : ℕ → Box} {g : ℕ → ℝ}
    (h : ∀ i : Fin 80, Box.Holds (g i) (f i)) :
    Box.Holds (∑ i : Fin 80, val weightN i * g i) (weighted f 80) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => val weightN i * g i)]
  suffices ∀ n ≤ 80, Box.Holds (∑ i ∈ Finset.range n, val weightN i * g i)
      (weighted f n) from this 80 le_rfl
  intro n hn
  induction n with
  | zero => simp [weighted, Box.point, Box.Holds]
  | succ n ih =>
    rw [Finset.sum_range_succ,weighted]
    exact Box.add (ih (by omega)) (Box.mul (Box.atPoint _) (h ⟨n,hn⟩))

end Bolza.Cub
