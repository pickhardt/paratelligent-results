import MirrorArithCore
import Mathlib.Data.Complex.Norm
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! Outward-rounded interval arithmetic on the grid 10^(-60) ℤ.
Validity is propagated by each operation. A quotient requires the entire
denominator interval to be strictly positive. -/

namespace Bolza.Mirror

theorem unit_pos_int : 0 < unit := by unfold unit; positivity

theorem unit_pos : 0 < (unit : ℝ) := Int.cast_pos.mpr unit_pos_int

namespace I

def Has (a : I) (x : ℝ) : Prop :=
  a.ok = true → (a.l : ℝ) ≤ x * unit ∧ x * unit ≤ (a.h : ℝ)

theorem ofInt_has (n : ℤ) : (ofInt n).Has n := by
  simp [Has, ofInt]

theorem Has.ofInt (n : ℤ) : (I.ofInt n).Has n := ofInt_has n

theorem zero_has : (0 : I).Has 0 := by
  simpa using ofInt_has 0

theorem one_has : (1 : I).Has 1 := by
  simpa using ofInt_has 1
variable {a b : I} {x y : ℝ}

theorem Has.add (h : a.Has x) (g : b.Has y) : (a+b).Has (x+y) := by
  intro ok
  obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp
    (show (a.ok && b.ok) = true from ok)
  change ((a.l+b.l : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((a.h+b.h : ℤ) : ℝ)
  rw [Int.cast_add, Int.cast_add, add_mul]
  exact ⟨add_le_add (h ha).1 (g hb).1, add_le_add (h ha).2 (g hb).2⟩

theorem Has.neg (h : a.Has x) : (-a).Has (-x) := by
  intro ok
  change ((-a.h : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((-a.l : ℤ) : ℝ)
  rw [Int.cast_neg, Int.cast_neg, neg_mul]
  exact ⟨neg_le_neg (h ok).2, neg_le_neg (h ok).1⟩

theorem Has.sub (h : a.Has x) (g : b.Has y) : (a-b).Has (x-y) := by
  intro ok
  obtain ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp
    (show (a.ok && b.ok) = true from ok)
  change ((a.l-b.h : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((a.h-b.l : ℤ) : ℝ)
  rw [Int.cast_sub, Int.cast_sub, sub_mul]
  exact ⟨sub_le_sub (h ha).1 (g hb).2, sub_le_sub (h ha).2 (g hb).1⟩

theorem Has.abs (h : a.Has x) : a.abs.Has |x| := by
  intro ok
  obtain ⟨hl, hh⟩ := h ok
  change ((max 0 (max a.l (-a.h)) : ℤ) : ℝ) ≤ _ ∧ _ ≤ ((max (-a.l) a.h : ℤ) : ℝ)
  rw [← abs_of_pos unit_pos, ← abs_mul]
  simp only [Int.cast_max, Int.cast_neg, Int.cast_zero]
  exact ⟨max_le (abs_nonneg _) (max_le (hl.trans (le_abs_self _))
    ((neg_le_neg hh).trans (neg_le_abs _))),
    abs_le.mpr ⟨neg_le.mp (le_max_left _ _) |>.trans hl, hh.trans (le_max_right _ _)⟩⟩

private theorem floor_le (n : ℤ) {d : ℤ} (hd : 0 < d) :
    ((n/d : ℤ) : ℝ) ≤ (n : ℝ) / d := by
  apply (le_div_iff₀ (Int.cast_pos.mpr hd)).mpr
  rw [← Int.cast_mul]
  exact Int.cast_le.mpr (Int.ediv_mul_le _ hd.ne')

private theorem roundOut_has {l u d : ℤ} {ok : Bool}
    (h : ok = true → 0 < d ∧ (l : ℝ) ≤ x * unit * d ∧ x * unit * d ≤ u) :
    (roundOut l u d ok).Has x := by
  intro v
  obtain ⟨hd, hl, hu⟩ := h v
  refine ⟨(floor_le l hd).trans ((div_le_iff₀ (Int.cast_pos.mpr hd)).mpr hl), ?_⟩
  change _ ≤ ((-((-u)/d) : ℤ) : ℝ)
  rw [Int.cast_neg, le_neg]
  apply (floor_le (-u) hd).trans
  rw [Int.cast_neg, neg_div, neg_le_neg_iff]
  exact (le_div_iff₀ (Int.cast_pos.mpr hd)).mpr hu

theorem rat_has (n : ℤ) (d : ℕ) : (rat n d).Has (n/d) := by
  apply roundOut_has
  intro ok
  have hd : 0 < d := of_decide_eq_true ok
  refine ⟨by exact_mod_cast hd, ?_⟩
  rw [Int.cast_mul, Int.cast_natCast, div_mul_eq_mul_div, div_mul_cancel₀ _ (by positivity)]
  exact ⟨le_rfl, le_rfl⟩

theorem Has.divNat (h : a.Has x) (n : ℕ) (hn : 0 < n) : (a.divNat n).Has (x/n) := by
  apply roundOut_has
  intro ok
  refine ⟨by exact_mod_cast hn, ?_⟩
  rw [Int.cast_natCast, div_mul_eq_mul_div, div_mul_cancel₀ _ (by positivity)]
  exact h ((Bool.and_eq_true _ _).mp ok).1

theorem Has.half (h : a.Has x) : a.half.Has (x/2) := by
  simpa [I.half] using h.divNat 2 (by decide)

private theorem prodBounds {l u r s x y : ℝ} (hx : l ≤ x ∧ x ≤ u) (hy : r ≤ y ∧ y ≤ s) :
    min (min (l*r) (l*s)) (min (u*r) (u*s)) ≤ x*y ∧
    x*y ≤ max (max (l*r) (l*s)) (max (u*r) (u*s)) := by
  have ends (t : ℝ) : min (t*r) (t*s) ≤ t*y ∧ t*y ≤ max (t*r) (t*s) := by
    rcases le_total 0 t with ht | ht
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy.1 ht),
        (mul_le_mul_of_nonneg_left hy.2 ht).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy.2 ht),
        (mul_le_mul_of_nonpos_left hy.1 ht).trans (le_max_left _ _)⟩
  rcases le_total 0 y with ht | ht
  · exact ⟨(min_le_left _ _).trans ((ends l).1.trans (mul_le_mul_of_nonneg_right hx.1 ht)),
      (mul_le_mul_of_nonneg_right hx.2 ht).trans ((ends u).2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans ((ends u).1.trans (mul_le_mul_of_nonpos_right hx.2 ht)),
      (mul_le_mul_of_nonpos_right hx.1 ht).trans ((ends l).2.trans (le_max_left _ _))⟩

theorem Has.mul (h : a.Has x) (g : b.Has y) : (a*b).Has (x*y) := by
  apply roundOut_has
  intro ok
  obtain ⟨ha, hb⟩ := (Bool.and_eq_true _ _).mp ok
  refine ⟨unit_pos_int, ?_⟩
  rw [show x*y*unit*unit = x*unit*(y*unit) by ring]
  simp only [Int.cast_min, Int.cast_max, Int.cast_mul]
  exact prodBounds (h ha) (g hb)

private theorem lowerQuot_le {n : ℤ} (hn : (n : ℝ) ≤ x*unit) (hb : 0 < b.l)
    (hy : (b.l : ℝ) ≤ y*unit ∧ y*unit ≤ b.h) :
    (lowerQuot n b : ℝ) ≤ x/y * unit := by
  have hl : (0 : ℝ) < b.l := Int.cast_pos.mpr hb
  have hp := hl.trans_le hy.1
  have hh := hp.trans_le hy.2
  have hd : 0 < (if 0 ≤ n then b.h else b.l) := by
    split
    · exact Int.cast_pos.mp hh
    · exact hb
  apply (floor_le (n*unit) hd).trans
  rw [Int.cast_mul]
  calc
    _ ≤ (n : ℝ) * unit / (y*unit) := by
      split
      next h =>
        exact div_le_div_of_nonneg_left
          (mul_nonneg (Int.cast_nonneg.mpr h) unit_pos.le) hp hy.2
      next h =>
        have hn' : (n : ℝ) ≤ 0 := Int.cast_nonpos.mpr (le_of_not_ge h)
        apply neg_le_neg_iff.mp
        rw [← neg_div, ← neg_div]
        exact div_le_div_of_nonneg_left
          (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hn' unit_pos.le)) hl hy.1
    _ ≤ x*unit*unit / (y*unit) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn unit_pos.le) hp.le
    _ = x/y * unit := by
      rw [mul_div_mul_right _ _ unit_pos.ne', div_mul_eq_mul_div]

theorem Has.div (h : a.Has x) (g : b.Has y) : (a/b).Has (x/y) := by
  intro ok
  change (a.ok && b.ok && decide (0 < b.l)) = true at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨ha, hb⟩, hl⟩ := ok
  refine ⟨lowerQuot_le (h ha).1 hl (g hb), ?_⟩
  change _ ≤ ((-lowerQuot (-a.h) b : ℤ) : ℝ)
  rw [Int.cast_neg, le_neg, ← neg_mul, ← neg_div]
  exact lowerQuot_le (h.neg ha).1 hl (g hb)

theorem Has.inv (h : a.Has x) : a.inv.Has x⁻¹ := by
  rw [← one_div]
  exact one_has.div h

theorem Has.le (h : a.Has x) (g : b.Has y) (e : a.le b = true) : x ≤ y := by
  simp only [I.le, Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨⟨ha, hb⟩, e⟩ := e
  exact le_of_mul_le_mul_right
    ((h ha).2.trans ((Int.cast_le.mpr e).trans (g hb).1)) unit_pos

private theorem floorSqrt_le (z : ℤ) {r : ℕ} (h : r*r ≤ z.toNat) :
    (r : ℝ) ≤ Real.sqrt z := by
  rcases le_total 0 z with hz | hz
  · apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact_mod_cast (show (r : ℤ) * r ≤ z from by
      calc
        _ ≤ (z.toNat : ℤ) := by exact_mod_cast h
        _ = z := Int.toNat_of_nonneg hz)
  · rw [Int.toNat_of_nonpos hz] at h
    have hr : r = 0 := by simpa using Nat.eq_zero_of_le_zero h
    rw [hr, Nat.cast_zero]
    exact Real.sqrt_nonneg _

private theorem sqrt_le_ceil (z : ℤ) {r : ℕ} (h : z.toNat ≤ r*r) :
    Real.sqrt z ≤ (r : ℝ) := by
  apply (Real.sqrt_le_left (by positivity)).mpr
  rw [sq]
  exact_mod_cast (show z ≤ (r : ℤ) * r from
    (Int.self_le_toNat z).trans (by exact_mod_cast h))

theorem Has.sqrt {a : I} {x : ℝ} (h : a.Has x) : a.sqrt.Has (Real.sqrt x) := by
  intro ok
  simp only [I.sqrt, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨v, lower⟩, upper⟩ := ok
  obtain ⟨hl, hu⟩ := h v
  have e : Real.sqrt x * unit = Real.sqrt (x * unit * unit) := by
    rw [mul_assoc, Real.sqrt_mul' _ (mul_self_nonneg _), Real.sqrt_mul_self unit_pos.le]
  rw [e]
  simp only [I.sqrt, Int.cast_natCast]
  refine ⟨(floorSqrt_le _ lower).trans (Real.sqrt_le_sqrt ?_),
    (Real.sqrt_le_sqrt ?_).trans (sqrt_le_ceil _ upper)⟩
  · rw [Int.cast_mul]
    exact mul_le_mul_of_nonneg_right hl unit_pos.le
  · rw [Int.cast_mul]
    exact mul_le_mul_of_nonneg_right hu unit_pos.le

end I

namespace C

def Has (a : C) (z : ℂ) : Prop := a.re.Has z.re ∧ a.im.Has z.im

variable {a b : C} {z w : ℂ}

theorem ofI_has {i : I} {x : ℝ} (h : i.Has x) : (ofI i).Has (x : ℂ) :=
  ⟨h, I.zero_has⟩

theorem zero_has : (0 : C).Has 0 := ⟨I.zero_has, I.zero_has⟩

theorem one_has : (1 : C).Has 1 := ⟨I.one_has, I.zero_has⟩

theorem imag_has : imag.Has Complex.I := ⟨I.zero_has,I.one_has⟩

theorem Has.add (h : a.Has z) (g : b.Has w) : (a+b).Has (z+w) :=
  ⟨h.1.add g.1, h.2.add g.2⟩

theorem Has.sub (h : a.Has z) (g : b.Has w) : (a-b).Has (z-w) :=
  ⟨h.1.sub g.1,h.2.sub g.2⟩

theorem Has.neg (h : a.Has z) : (-a).Has (-z) :=
  ⟨h.1.neg,h.2.neg⟩

theorem Has.mul (h : a.Has z) (g : b.Has w) : (a*b).Has (z*w) :=
  ⟨(h.1.mul g.1).sub (h.2.mul g.2), (h.1.mul g.2).add (h.2.mul g.1)⟩

theorem Has.conj (h : a.Has z) : a.conj.Has (star z) :=
  ⟨h.1,h.2.neg⟩

theorem Has.normSq (h : a.Has z) : a.normSq.Has (Complex.normSq z) :=
  (h.1.mul h.1).add (h.2.mul h.2)

theorem Has.inv (h : a.Has z) : a.inv.Has z⁻¹ := by
  rw [Has, Complex.inv_re, Complex.inv_im]
  exact ⟨h.1.div h.normSq,h.2.neg.div h.normSq⟩

theorem Has.bound (h : a.Has z) : a.bound.Has ‖z‖ := h.normSq.sqrt

end C

theorem I.Has.ofI {a : I} {x : ℝ} (h : a.Has x) : (C.ofI a).Has (x:ℂ) := C.ofI_has h

#print axioms C.Has.bound
#print axioms C.Has.inv
end Bolza.Mirror
