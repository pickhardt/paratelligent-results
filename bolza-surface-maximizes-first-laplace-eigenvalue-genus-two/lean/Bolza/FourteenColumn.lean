import Chart
import FourteenColumnIntegral

/-! A root at radius at most s improves both radial estimates.
All roots are counted with multiplicity. The angular lower bound
is obtained from the ordinary polar integral in FourteenColumnPolar. -/
namespace Bolza.Column
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1500000

def product (z : Fin 5 → ℂ) (r : ℝ) := ∏ i, max r ‖z i‖

def Radial (p : Quintic) (α β : ℂ) (M : ℝ) : Prop :=
  ∃ (z : Fin 5 → ℂ) (f : ℝ → ℝ),
    (∀ x, p.eval x = ∏ i, (x - z i)) ∧ (∀ i, ‖z i‖ ≤ 1) ∧
    IntegrableOn f (Ioi 0) ∧ M = (∫ r in Ioi (0:ℝ), f r) ∧
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
      0 ≤ f r ∧ r * (max ‖α‖ (‖β‖ * r))^2 ≤ f r * product z r

private theorem product_le {z : Fin 5 → ℂ} {s r : ℝ} (e : ∀ i, ‖z i‖ ≤ 1)
    (i : Fin 5) (h : ‖z i‖ ≤ s) (hr : 0 < r) :
    product z r ≤ (max r 1)^4 * max r s := by
  have u : i ∈ (Finset.univ : Finset (Fin 5)) := Finset.mem_univ i
  rw [product,← Finset.prod_erase_mul _ _ u]
  have k : (∏ _j ∈ Finset.univ.erase i, max r 1) = (max r 1)^4 := by
    rw [Finset.prod_const, Finset.card_erase_of_mem u]
    rfl
  rw [← k]
  apply mul_le_mul _ (max_le_max le_rfl h) (le_max_of_le_left hr.le)
  · exact Finset.prod_nonneg fun j _ => le_max_of_le_left hr.le
  · exact Finset.prod_le_prod (fun j _ => le_max_of_le_left hr.le) (fun j _ => max_le_max le_rfl (e j))

variable {p : Quintic} {α β : ℂ} {M : ℝ}

private theorem Radial.both (h : Radial p α β M) {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (k : ∀ z : Fin 5 → ℂ, (∀ x, p.eval x = ∏ i, (x - z i)) →
      (∀ i, ‖z i‖ ≤ 1) → ∃ i, ‖z i‖ ≤ s) :
    (4/3-s/2)*‖α‖^2 ≤ M ∧ (4/3-s^3/12)*‖β‖^2 ≤ M := by
  obtain ⟨z,f,e,u,m,rfl,y⟩ := h
  obtain ⟨i,d⟩ := k z e u
  have g : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)),
      ‖α‖^2 * r^(0+1:ℕ) ≤ f r * ((max r 1)^4 * max r s) ∧
      ‖β‖^2 * r^(2+1:ℕ) ≤ f r * ((max r 1)^4 * max r s) := by
    filter_upwards [y,ae_restrict_mem measurableSet_Ioi] with r h hr
    have a : 0 < r := hr
    have b := h.2.trans (mul_le_mul_of_nonneg_left (product_le u i d a) h.1)
    constructor
    · rw [zero_add,pow_one,mul_comm]
      exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2) a.le) b
    · rw [show ‖β‖^2 * r^(2+1:ℕ) = r * (‖β‖*r)^2 by ring]
      exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (mul_nonneg (norm_nonneg _) a.le) (le_max_right _ _) 2) a.le) b
  constructor
  · refine le_trans (le_of_eq ?_) (moments hs hs' (n:=0) (m:=4) rfl (by decide) m (g.mono fun _ h => h.1))
    norm_num
    field_simp
    ring
  · refine le_trans (le_of_eq ?_) (moments hs hs' (n:=2) (m:=2) rfl (by decide) m (g.mono fun _ h => h.2))
    norm_num
    field_simp
    ring

theorem Radial.coarse (h : Radial p α β M) :
    ‖α‖^2 ≤ (6/5)*M ∧ ‖β‖^2 ≤ (6/5)*M := by
  obtain ⟨a,b⟩ := h.both zero_lt_one le_rfl (fun _ _ u => ⟨0,u 0⟩)
  constructor
  · linarith only [a]
  · linarith only [b,sq_nonneg ‖β‖]

theorem Radial.fine (h : Radial p α β M)
    (small : ∃ z : ℂ, ‖z‖ < 0.16 ∧ p.eval z = 0) :
    ‖α‖^2 ≤ 0.801*M ∧ ‖β‖^2 ≤ 0.801*M := by
  obtain ⟨x,hx,e⟩ := small
  have k (z : Fin 5 → ℂ) (v : ∀ x, p.eval x = ∏ i, (x - z i))
      (_ : ∀ i, ‖z i‖ ≤ 1) : ∃ i, ‖z i‖ ≤ 0.16 := by
    rw [v] at e
    obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp e
    exact ⟨i,by rw [← sub_eq_zero.mp hi]; exact hx.le⟩
  obtain ⟨a,b⟩ := h.both (by norm_num) (by norm_num) k
  constructor
  · linarith only [a,sq_nonneg ‖α‖]
  · linarith only [b,sq_nonneg ‖β‖]

#print axioms Radial.coarse
#print axioms Radial.fine
end
end Bolza.Column
