import WCouplingAxes

/-! # The trace of the mixed matrix

Move each real linear combination of the auxiliary gradients from
the Hilbert space into the pointwise pairing before integrating. -/
namespace Bolza.Moment.Cross
open MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    (g : Fin 3 → Lp ℂ 2 μ) (h : Fin 2 → Lp ℂ 2 μ) (r : Fin 3 → Lp ℂ ⊤ μ)
def state (x : X) := (Fiber.mk (fun i => g i x) (fun i => h i x)
    (fun i => r i x)).bundle true

private theorem mixed_entry (a : Lp ℂ ⊤ μ) (b c e : Lp ℂ 2 μ) (r s : ℝ) :
    Integrable (fun x => variation (a x) (b x) (r • c x + s • e x)) μ ∧
    (varPair μ).apply a b (r • c + s • e) =
      ∫ x, variation (a x) (b x) (r • c x + s • e x) ∂μ := by
  have t : (fun x => variation (a x) (b x) ((r • c + s • e) x)) =ᵐ[μ]
      fun x => variation (a x) (b x) (r • c x + s • e x) := by
    filter_upwards [Lp.coeFn_add (r • c) (s • e),Lp.coeFn_smul r c,Lp.coeFn_smul s e]
      with x h f g
    simp only [h,Pi.add_apply,f,g,Pi.smul_apply]
  exact ⟨(varInt μ _ _ _).congr t,integral_congr_ae t⟩

def comb (j : Fin 3) : Lp ℂ 2 μ :=
  if j = 0 then (-Real.sqrt 3 / 2 : ℝ) • h 0 + (-(1:ℝ)/2) • h 1 else
  if j = 1 then (-Real.sqrt 3 / 2 : ℝ) • h 0 + ((1:ℝ)/2) • h 1 else
  (0:ℝ) • h 0 + (1:ℝ) • h 1

theorem entry (i j : Fin 3) :
    Integrable (fun x => term (state g h r x) i j) μ ∧
      (varPair μ).apply (r i) (g j) (comb h j) = M μ (state g h r) i j := by
  have e := mixed_entry (r i) (g j) (h 0) (h 1)
  by_cases a : j = 0
  · subst j; exact e (-Real.sqrt 3 / 2) (-(1:ℝ)/2)
  by_cases b : j = 1
  · subst j; exact e (-Real.sqrt 3 / 2) ((1:ℝ)/2)
  have z := e 0 1
  simp only [zero_smul,one_smul,zero_add] at z
  simp only [M,comb,term,aux,a,b,if_false,zero_smul,one_smul,zero_add]
  exact z

#print axioms entry
end
end Bolza.Moment.Cross
