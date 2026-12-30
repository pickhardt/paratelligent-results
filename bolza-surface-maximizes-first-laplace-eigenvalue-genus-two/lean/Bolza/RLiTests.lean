import IPeriodPair

/-! # Bilinear extension of the four elementary pairings -/
namespace Bolza.Geo.SheetPair
open MeasureTheory PeriodHodge
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 13500

variable {Q f g : ℂ → ℂ} {v w t : Ambient}

private theorem integrate_lin {p q r : ℂ → ℂ} {x y z a b : ℂ}
    (h₁ : Integrable p ∧ x = ∫ u, p u) (h₂ : Integrable q ∧ y = ∫ u, q u)
    (c : z = a*x+b*y) (e : ∀ u, r u = a*p u + b*q u) : Integrable r ∧ z = ∫ u, r u := by
  rw [funext e]
  have i := h₁.1.const_mul a
  have j := h₂.1.const_mul b
  refine ⟨i.add j,?_⟩
  rw [integral_add i j,integral_const_mul,integral_const_mul,← h₁.2,← h₂.2,c]

theorem elementary_left (a b : ℂ)
    (h₁ : Relation Q (form (fun _ => 1)) (form g) v t)
    (h₂ : Relation Q (form id) (form g) w t) :
    Relation Q (form (fun x => a + b*x)) (form g) (a • v + b • w) t := by
  intro m
  apply integrate_lin (a:=a) (b:=b) (h₁ m) (h₂ m)
  · rw [map_add,map_smul,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
      LinearMap.smul_apply,smul_eq_mul,smul_eq_mul]
  · intro x
    cases m
    · simp [zero]
    · simp only [density,form,id_eq,mix]
      ring

theorem elementary_right (a b : ℂ)
    (h₁ : Relation Q (form f) (form (fun _ => 1)) t v)
    (h₂ : Relation Q (form f) (form id) t w) :
    Relation Q (form f) (form (fun x => a + b*x)) t (a • v + b • w) := by
  intro m
  cases m
  · apply integrate_lin (a:=a) (b:=b) (h₁ false) (h₂ false)
    · simp only [Bool.false_eq_true,if_false,map_add,map_smul,smul_eq_mul]
    · intro x
      simp [zero]
  · apply integrate_lin (a:=conj a) (b:=conj b) (h₁ true) (h₂ true)
    · have e : bar (a • v + b • w) = conj a • bar v + conj b • bar w := by
        funext i
        simp [bar]
      simp only [if_true,e,map_add,map_smul,smul_eq_mul]
    · intro x
      simp only [density,form,id_eq,mix,map_div₀,map_add,map_mul,map_one]
      ring

theorem change_on_roots {f' g' : ℂ → ℂ}
    (h : Relation Q (form f) (form g) v w)
    (e : ∀ x, Q x ≠ 0 → f x = f' x) (j : ∀ x, Q x ≠ 0 → g x = g' x) :
    Relation Q (form f') (form g') v w := by
  intro m
  have same : density Q (form f') (form g') m = density Q (form f) (form g) m := by
    funext x
    by_cases z : Q x = 0
    · have n : root Q x = 0 := pow_eq_zero (n:=2) ((root_sq Q x).trans z)
      simp [density,form,n]
    · simp only [density,form,e x z,j x z]
  rw [same]
  exact h m

#print axioms elementary_left
#print axioms elementary_right
#print axioms change_on_roots
end
end Bolza.Geo.SheetPair
