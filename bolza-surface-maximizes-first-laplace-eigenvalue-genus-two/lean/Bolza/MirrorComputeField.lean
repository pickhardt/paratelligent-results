import MirrorComputeDefs
import Mathlib.Data.Complex.BigOperators
import RadialTile

/-! Identify the coefficient computation, including all imaginary signs,
with the explicit real radial fields on the tile. The ordered list identity
below checks both the channel order and every literal in the input. -/
namespace Bolza.Mirror
open Finset Radial
noncomputable section
set_option maxHeartbeats 2000000

def blockValue (lam : ℤ) (r : Option ℕ) (n : ℕ) (w : ℂ) (a : ℕ × ℤ) : ℂ :=
  ((coeff lam a.1 a.2 n / 2 : ℝ) : ℂ) * phase r a.1 * w ^ (n+a.1)

def mode (i n : ℕ) (w : ℂ) : ℂ :=
  let b := input i
  (b.2.2.map (blockValue b.1 b.2.1 n w)).sum

def complexPart (i : ℕ) (w : ℂ) : ℂ :=
  ∑ n ∈ range 25, mode i n w * star (w ^ n)

def channel (i : ℕ) (w : ℂ) : ℂ :=
  complexPart i w + star (complexPart i w)

private theorem radial_sum (l : ℤ) (m : ℕ) (a : ℤ) (s : ℝ) (N : ℕ) :
    Radial.expansion l m a N s = ∑ n ∈ range (N+1), Radial.coeff l m a n * s^n := by
  induction N with
  | zero => simp [Radial.expansion]
  | succ n ih =>
    rw [Radial.expansion, sum_range_succ, ih]

private theorem phase_re (r : Option ℕ) (m : ℕ) (w : ℂ) :
    (phase r m * w^m).re = Radial.angular r m w := by
  cases r with
  | none => simp [phase, Radial.angular]
  | some q =>
    by_cases h : m%8 = q <;> simp [phase, Radial.angular, h, Complex.mul_re]

private theorem term_re (l : ℤ) (r : Option ℕ) (w : ℂ) (a : ℕ × ℤ) (n : ℕ) :
    2 * (blockValue l r n w a * star (w^n)).re =
      Radial.angular r a.1 w * (Radial.coeff l a.1 a.2 n * (‖w‖^2)^n) := by
  have he : w^n * star (w^n) = (((‖w‖^2)^n : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, Complex.norm_pow,
        ← pow_mul, ← pow_mul, Nat.mul_comm n 2]
  have eq : blockValue l r n w a * star (w^n) =
      (((Radial.coeff l a.1 a.2 n/2 * (‖w‖^2)^n : ℝ) : ℂ)) * (phase r a.1 * w^a.1) := by
    rw [blockValue, pow_add, Complex.ofReal_mul, ← he]
    ring
  rw [eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, phase_re]
  ring

private theorem sum_re (l : ℤ) (r : Option ℕ) (L : Literal.Block) (w : ℂ) :
    2 * (∑ n ∈ range 25,
        (L.map (blockValue l r n w)).sum * star (w^n)).re =
      Radial.channel (Radial.expansion l) r L w := by
  unfold Radial.channel
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib, Complex.add_re, mul_add]
    rw [ih]
    congr 1
    rw [Complex.re_sum, mul_sum, radial_sum, mul_sum]
    exact sum_congr rfl (fun n _ => term_re l r w a n)

theorem channel_eq (i : ℕ) (w : ℂ) :
    channel i w =
      ((Radial.channel (Radial.expansion (input i).1) (input i).2.1 (input i).2.2 w : ℝ) : ℂ) := by
  rw [channel, Complex.star_def, Complex.add_conj]
  exact congrArg Complex.ofReal (sum_re _ _ _ _)

def offset : Radial.Family → ℕ
  | .T => 0
  | .U => 3
  | .E => 7

theorem entries_eq (t : Radial.Family) :
    (List.range t.entries.length).map (fun q => input (offset t + q)) =
      t.entries.map (fun c => (t.idx, c)) := by
  cases t <;> decide +kernel

theorem field_eq (t : Radial.Family) (w : ℂ) :
    (List.range t.entries.length).map (fun q => channel (offset t + q) w) =
      (t.field w).map Complex.ofReal := by
  let f := fun c : ℤ × Radial.Channel =>
    ((Radial.channel (Radial.expansion c.1) c.2.1 c.2.2 w : ℝ) : ℂ)
  have h := congrArg (List.map f) (entries_eq t)
  simpa only [f, List.map_map, Function.comp_def, Radial.Family.field, channel_eq] using h

#print axioms field_eq
end
end Bolza.Mirror
