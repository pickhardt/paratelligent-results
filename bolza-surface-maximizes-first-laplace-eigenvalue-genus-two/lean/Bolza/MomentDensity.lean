import MomentDensityBase

/-! # The coefficient for the weighted energy and scalar mass

Use the same pointwise construction on the polynomial and corrected
triples. The sharp size bound for each triple is an input. The change
of the mean follows from the distances of the individual samples. -/
namespace Bolza.Moment
open First MeasureTheory Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    (u : Fin 3 → Sample (Lp ℂ ⊤ μ) 0.535 allowance.q)
    (size : ∀ b, ∀ᵐ x ∂μ, rms (fun i => (u i).val b x) ≤ 0.096)

private def averageFn (b : Bool) (x : X) : ℂ := ↑(rms (fun i => (u i).val b x))

private theorem average_meas (b : Bool) : AEStronglyMeasurable (averageFn u b) μ := by
  let F : ℂ × ℂ × ℂ → ℂ := fun z => ↑((‖z.1‖^2 + ‖z.2.1‖^2 + ‖z.2.2‖^2) / 3 : ℝ)
  have c : Continuous F := by unfold F; fun_prop
  have a (i : Fin 3) := Lp.aestronglyMeasurable ((u i).val b)
  unfold averageFn
  simpa only [rms,Fin.sum_univ_three,Function.comp_def,F] using
    c.comp_aestronglyMeasurable ((a 0).prodMk ((a 1).prodMk (a 2)))

include size in
private theorem average_bound (b : Bool) : ∀ᵐ x ∂μ, ‖averageFn u b x‖ ≤ 0.096 := by
  filter_upwards [size b] with x hx
  rw [averageFn,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (rms_nonneg _)]
  exact hx

include size in
private theorem average_mem (b : Bool) : MemLp (averageFn u b) ⊤ μ :=
  memLp_top_of_bound (average_meas u b) _ (average_bound u size b)

private def averageLp (b : Bool) : Lp ℂ ⊤ μ :=
  (average_mem u size b).toLp (averageFn u b)

private theorem averageLp_ae (b : Bool) : ∀ᵐ x ∂μ, averageLp u size b x = averageFn u b x :=
  (average_mem u size b).coeFn_toLp

private theorem average_norm (b : Bool) : ‖averageLp u size b‖ ≤ 0.096 := by
  apply bound_sup _ (by norm_num)
  filter_upwards [averageLp_ae u size b,average_bound u size b] with x e le
  rw [e]
  exact le

private theorem average_close :
    ‖averageLp u size true - averageLp u size false‖ ≤ allowance.m := by
  have nonneg : 0 ≤ allowance.q := (norm_nonneg _).trans (u 0).close
  change _ ≤ 2 * 0.535 * allowance.q
  apply bound_sup _ (by positivity)
  have h (i : Fin 3) : ∀ᵐ x ∂μ, ‖(u i).field x‖ ≤ 0.535 ∧
      ‖(u i).poly x‖ ≤ 0.535 ∧ ‖(u i).field x - (u i).poly x‖ ≤ allowance.q := by
    filter_upwards [sup_bound _ (u i).new, sup_bound _ (u i).old,
      sup_bound _ (u i).close, Lp.coeFn_sub (u i).field (u i).poly] with x a b c e
    rw [e,Pi.sub_apply] at c
    exact ⟨a,b,c⟩
  filter_upwards [ae_all_iff.mpr h, averageLp_ae u size true, averageLp_ae u size false,
    Lp.coeFn_sub (averageLp u size true) (averageLp u size false)] with x h₀ t f eq
  rw [eq,Pi.sub_apply,t,f,averageFn,averageFn,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs]
  exact rms_close h₀

def average : Sample (Lp ℂ ⊤ μ) 0.096 allowance.m :=
  ⟨averageLp u size false, averageLp u size true, average_norm u size false,
   average_norm u size true, average_close u size⟩

theorem average_ae (b : Bool) :
    ∀ᵐ x ∂μ, (average u size).val b x = (rms (fun i => (u i).val b x) : ℂ) := by
  cases b
  · exact averageLp_ae u size false
  · exact averageLp_ae u size true

#print axioms average
#print axioms average_ae
end
end Bolza.Moment
