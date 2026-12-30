import QuadPoly
import Signs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Klein.Quad
abbrev Poly := List ℤ
set_option maxHeartbeats 1800000

def plus : Poly → Poly → Poly
  | [], b => b
  | a, [] => a
  | a::p,b::q => (a+b)::plus p q

def sc (c : ℤ) (p : Poly) : Poly := p.map fun x => c*x
def mul : Poly → Poly → Poly
  | [],_ => []
  | a::p,q => plus (sc a q) (0::mul p q)
def even : Poly → Poly
  | [] => []
  | a::p => a::0::even p
def powP (p : Poly) : ℕ → Poly
  | 0 => [1]
  | n+1 => mul (powP p n) p

theorem evalPlus (p q : Poly) (x : ℝ) : ev (plus p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [plus,ev]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,ev]
    | cons b q => rw [plus,ev,ih,ev,ev]; push_cast; ring

theorem evalSc (c : ℤ) (p : Poly) (x : ℝ) : ev (sc c p) x = c * ev p x := by
  unfold sc
  induction p with
  | nil => simp [ev]
  | cons a p ih => rw [List.map_cons,ev,ih,ev]; push_cast; ring

theorem evalMul (p q : Poly) (x : ℝ) : ev (mul p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [mul,ev]
  | cons a p ih => rw [mul,evalPlus,evalSc,ev,ih,ev]; push_cast; ring

theorem evalPow (p : Poly) (n : ℕ) (x : ℝ) : ev (powP p n) x = (ev p x)^n := by
  induction n with
  | zero => simp [ev,powP]
  | succ n ih => rw [powP,evalMul,ih,pow_succ]

theorem evalEven (p : Poly) (x : ℝ) : ev (even p) x = ev p (x^2) := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [even,ev,ev,ih,ev]; push_cast; ring

theorem hom (p : Poly) (x : ℝ) : Signs.ev p x 1 = ev p x := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [Signs.ev,ev,ih]

theorem pos {p : Poly} {k : ℕ} (h : Signs.check k p = true) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ ev p x := by
  rw [← hom]
  exact Signs.sound k p h x 1 hx (by norm_num)

/-- Coefficients after replacing x by x+1. -/
def shift : Poly → Poly
  | [] => []
  | a::p => plus [a] (mul [1,1] (shift p))

def argument (p : Poly) : Poly :=
  shift ((p.zipIdx.map fun (a,i) => a * (4:ℤ)^i).reverse)

theorem evalShift (p : Poly) (x : ℝ) : ev (shift p) x = ev p (1+x) := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [shift,evalPlus,evalMul,ih]; simp [ev]

theorem reverseEval (p : Poly) (y : ℝ) (hy : 0 < y) :
    y * ev p.reverse y = y^p.length * ev p (1/y) := by
  induction p with
  | nil => simp [ev]
  | cons a p ih =>
    rw [← hom, List.reverse_cons,Signs.append,List.length_reverse,hom,
      List.length_cons,ev,pow_succ]
    calc
      _ = y * ev p.reverse y + y^p.length*y*a := by ring
      _ = _ := by rw [ih]; field_simp; ring

theorem scaleFour (p : Poly) (n : Nat) (x : ℝ) :
    ev ((p.zipIdx n).map fun (a,i) => a * (4:ℤ)^i) x = 4^n * ev p (4*x) := by
  induction p generalizing n with
  | nil => simp [ev]
  | cons a p ih =>
    simp only [List.zipIdx_cons,List.map_cons,ev,ih,pow_succ]
    push_cast; ring

theorem interval {p : Poly} {k : ℕ} (ok : Signs.check k (argument p) = true)
    {x : ℝ} (hx : 0 < x) (hu : x ≤ 4) : 0 ≤ ev p x := by
  let y := 4/x
  have hy : 0 < y := by unfold y; positivity
  have ge : 1 ≤ y := (le_div_iff₀ hx).mpr (by linarith)
  have h := pos ok (show 0 ≤ y-1 by linarith)
  unfold argument at h
  rw [evalShift,show 1 + (y-1) = y by ring] at h
  have a := mul_nonneg hy.le h
  rw [reverseEval _ _ hy,scaleFour,show 4*(1/y)=x by unfold y; field_simp] at a
  simp only [pow_zero,one_mul] at a
  exact nonneg_of_mul_nonneg_right a (pow_pos hy _)
end Klein.Quad
