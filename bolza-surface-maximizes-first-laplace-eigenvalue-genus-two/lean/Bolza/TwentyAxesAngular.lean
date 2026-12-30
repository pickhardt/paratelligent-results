import TwentyAxes
import TwentyWedge

/-! # Rotation of real and signed imaginary radial blocks

For a pair of opposite residues, the imaginary channel is negated
on the negative residue. The same real rotation then acts on both
kinds of terms, independently of the radial polynomial. -/
namespace Bolza.Quasi.Mirrors
open Radial
noncomputable section
set_option maxHeartbeats 3700000
set_option maxRecDepth 13000
namespace Angular

def phase : ℂ := (r:ℂ) * (1-Complex.I)

theorem phase_two : phase ^ 2 = -Complex.I := by
  simpa only [spin,r,phase,sq,mul_one] using spin_twice 1

theorem phase_four : phase ^ 4 = -1 := by
  rw [show (4 : ℕ) = 2 + 2 by decide,pow_add,phase_two,neg_mul_neg,Complex.I_mul_I]

theorem phase_eight : phase ^ 8 = 1 := by
  rw [show (8 : ℕ) = 4 + 4 by decide,pow_add,phase_four,neg_mul_neg,one_mul]

theorem spin_pow (z : ℂ) (m : ℕ) :
    spin z ^ m = phase ^ (m % 8) * z ^ m := by
  have h : phase ^ m = phase ^ (m % 8) := by
    conv_lhs => rw [← Nat.mod_add_div m 8, pow_add,pow_mul,phase_eight,one_pow,mul_one]
  change (phase * z) ^ m = _
  rw [mul_pow,h]

def Turn (u v : ℕ) (a b : ℝ) : Prop :=
  v ≠ u ∧ (phase ^ u).re = a ∧ (phase ^ u).im = -b ∧
    (phase ^ v).re = a ∧ (phase ^ v).im = b

theorem turn1 : Turn 1 7 r r := by
  rw [Turn, show phase ^ 7 = phase ^ 4 * (phase ^ 2 * phase) by ring,phase_four,phase_two]
  norm_num [phase]

theorem turn2 : Turn 2 6 0 1 := by
  rw [Turn, show phase ^ 6 = phase ^ 4 * phase ^ 2 by ring,phase_four,phase_two]
  norm_num

theorem turn3 : Turn 3 5 (-r) r := by
  rw [Turn, show phase ^ 5 = phase ^ 4 * phase by ring,phase_four,
    show phase ^ 3 = phase ^ 2 * phase by ring,phase_two]
  norm_num [phase]

variable {u v : ℕ} {a b : ℝ}

theorem Turn.single (h : Turn u v a b) (z : ℂ) (m : ℕ) (hm : m%8 = u ∨ m%8 = v) :
    angular none m (spin z) = a * angular none m z + b * angular (some u) m z ∧
    angular (some u) m (spin z) = (-b) * angular none m z + a * angular (some u) m z := by
  obtain ⟨hne,au,bu,av,bv⟩ := h
  rcases hm with h|h <;>
    simp only [angular, spin_pow, h, hne, if_true, if_false, Complex.mul_re, Complex.mul_im,
      au,bu,av,bv] <;> constructor <;> ring

variable (f : ℕ → ℤ → ℕ → ℝ → ℝ) (p : Block) (z : ℂ)
theorem pair (h : Turn u v a b)
    (hv : p.all fun q => q.1 % 8 == u || q.1 % 8 == v) :
    channel f none p (spin z) =
      a * channel f none p z + b * channel f (some u) p z ∧
    channel f (some u) p (spin z) =
      (-b) * channel f none p z + a * channel f (some u) p z := by
  induction p with
  | nil => simp [channel]
  | cons q p ih =>
    simp only [List.all_cons,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hv
    obtain ⟨e,g⟩ := h.single z q.1 hv.1
    obtain ⟨j,k⟩ := ih hv.2
    unfold channel at j k ⊢
    simp only [List.map_cons,List.sum_cons,j,k]
    simp only [norm_spin,e,g]
    constructor <;> ring

theorem real (u : ℕ) (a : ℝ) (ha : phase ^ u = (a:ℂ))
    (hv : p.all fun q => q.1 % 8 == u) :
    channel f none p (spin z) = a * channel f none p z := by
  induction p with
  | nil => simp [channel]
  | cons q p ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at hv
    have ih' := ih hv.2
    unfold channel at ih' ⊢
    simp only [List.map_cons,List.sum_cons,ih']
    simp only [norm_spin,angular,spin_pow,hv.1,ha,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
    ring

theorem star_re : channel f none p (star z) = channel f none p z := by
  simp only [channel,angular,norm_star]
  simp only [Complex.star_def,← map_pow,Complex.conj_re]

theorem star_im (u : ℕ) : channel f (some u) p (star z) = -channel f (some u) p z := by
  induction p with
  | nil => simp [channel]
  | cons q p ih =>
    unfold channel at ih ⊢
    simp only [List.map_cons,List.sum_cons,ih]
    simp only [norm_star,angular]
    simp only [Complex.star_def,← map_pow,Complex.conj_im]
    split <;> ring

#print axioms pair
#print axioms real
end Angular
end
end Bolza.Quasi.Mirrors
