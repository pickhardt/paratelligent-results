import BoxState
import RoughFactor
import Mathlib.Tactic.FinCases

/-!
The four-edge words control the real twist coordinates. Pair a state
with constant sign and the state having the same sign on the chosen
edge and opposite signs on all other edges. All other twists cancel
in the sum of their exponents. Exactly two seam factors in the second
state have a sign change.
-/
namespace Klein.Box.Tetra
open Real Finset
noncomputable section
set_option maxHeartbeats 2400000

private def uniform (b : Bool) : ℕ := if b then 15 else 0
private def single (b : Bool) (j : Fin 4) : ℕ := if b then 2^j.val else 15 - 2^j.val

private theorem masks : ∀ (b : Bool) (j : Fin 4),
    uniform b < 16 ∧ single b j < 16 ∧ uniform b ≠ single b j := by
  decide +kernel

private theorem covered : ∀ i : Fin 12, 6 ≤ i.val →
    ∃ (w : Fin 15) (j : Fin 4), 12 ≤ w.val ∧ twist (edge w.val j.val) = i := by
  decide +kernel

private def lower (m k : ℕ) : ℝ :=
  if sign m k * sign m ((k+1)%4) = 1 then 1 else 0.35

private theorem lower_prod (b : Bool) (j : Fin 4) :
    ((List.range 4).map (lower (uniform b))).prod = 1 ∧
    ((List.range 4).map (lower (single b j))).prod = 0.1225 := by
  rw [show List.range 4 = [0,1,2,3] by decide]
  fin_cases j <;> cases b <;>
    norm_num [uniform,single,lower,sign,Nat.testBit,Nat.shiftRight_eq_div_pow]

private theorem offsets (w : ℕ) (hw : 12 ≤ w) (b : Bool) (j : Fin 4) (x : Point) :
    ((List.range 4).map (fun k => offset w (uniform b) k x)).sum +
      ((List.range 4).map (fun k => offset w (single b j) k x)).sum =
    if b then x (twist (edge w j.val)) else -x (twist (edge w j.val)) := by
  rw [show List.range 4 = [0,1,2,3] by decide]
  fin_cases j <;> cases b <;>
    norm_num [offset,shift,not_lt.mpr hw,uniform,single,sign,Nat.testBit,Nat.shiftRight_eq_div_pow] <;>
    ring

private theorem product_lb {x : Point}
    (bound : ∀ a : Link, (if a.sign = 1 then 1 else (0.35:ℝ)) ≤ a.factor x)
    (w m : ℕ) (hw : count w = 4) (l : List ℕ) :
    0 ≤ (l.map (lower m)).prod ∧
    (l.map (lower m)).prod ≤ (l.map (fun k => (link w m k).factor x)).prod := by
  induction l with
  | nil => simp
  | cons k l ih =>
    have a : 0 ≤ lower m k := by unfold lower; split <;> norm_num
    have e : lower m k ≤ (link w m k).factor x := by
      simpa only [lower, link, hw] using bound (link w m k)
    simp only [List.map_cons,List.prod_cons]
    exact ⟨mul_nonneg a ih.1,mul_le_mul e ih.2 ih.1 (a.trans e)⟩

private theorem signed_twist {x : Point}
    (h : ∀ i : Fin 12, i.val < 6 → Cuff (x i))
    (w : Fin 15) (hw : 12 ≤ w.val) (u : (word w).value x ≤ cosh 2.095)
    (b : Bool) (j : Fin 4) :
    (if b then x (twist (edge w.val j.val)) else -x (twist (edge w.val j.val))) ≤ 5.5 := by
  have hc : count w.val = 4 := if_neg (not_lt.mpr hw)
  have hp : Positive x := fun i hi => lt_of_lt_of_le (by norm_num) (h i hi).1
  have hm := masks b j
  have sub : ({uniform b, single b j} : Finset ℕ) ⊆ range 16 := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl | rfl
    · exact mem_range.mpr hm.1
    · exact mem_range.mpr hm.2.1
  have e : exp ((route w.val (uniform b)).value x) +
      exp ((route w.val (single b j)).value x) ≤ cosh 2.095 := by
    apply le_trans _ u
    simp only [Word.value,word,hc,show (2:ℕ)^4 = 16 by decide]
    rw [← sum_pair (f := fun m => exp ((route w.val m).value x)) hm.2.2]
    exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => (exp_pos _).le)
  rw [state _ _ hp, state _ _ hp,hc] at e
  have lb := fun m => (product_lb (fun a => a.factor_lb h) w.val m hc (List.range 4)).2
  have l := lower_prod b j
  rw [← offsets w.val hw b j x]
  exact twist_of_terms (l.1.ge.trans (lb (uniform b))) (l.2.ge.trans (lb (single b j))) e

/-- Each twist occurs in a retained quadrilateral. Two pairs of positive
terms in that quadrilateral bound it from above and below. -/
theorem twist_bound {x : Point} (h : ∀ i : Fin 12, i.val < 6 → Cuff (x i))
    (u : ∀ i : Fin 15, 12 ≤ i.val → (word i).value x ≤ Real.cosh 2.095)
    (i : Fin 12) (hi : 6 ≤ i.val) : |x i| ≤ 5.5 := by
  obtain ⟨w,j,hw,rfl⟩ := covered i hi
  rw [abs_le]
  exact ⟨neg_le.mp (signed_twist h w hw (u w hw) false j), signed_twist h w hw (u w hw) true j⟩

#print axioms twist_bound
end
end Klein.Box.Tetra
