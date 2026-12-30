import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-! Counting the simple roots of a monic complex polynomial. Its
Horner expression lets us use Liouville's theorem and synthetic division
directly on the function and its analytic derivative. -/
namespace Bolza.Geo.Quintic
open Bornology Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

inductive Horner : ℕ → (ℂ → ℂ) → Prop
  | one : Horner 0 (fun _ => 1)
  | step {n : ℕ} {f : ℂ → ℂ} (hf : Horner n f) (c : ℂ) :
      Horner (n+1) (fun z => z * f z + c)

namespace Horner
variable {n : ℕ} {f : ℂ → ℂ}

theorem diff (hf : Horner n f) : Differentiable ℂ f := by
  induction hf with
  | one => exact differentiable_const _
  | step _ c ih => exact (differentiable_id.mul ih).add_const c

private theorem growth (h : ∀ᶠ z in cobounded ℂ, 1 ≤ ‖f z‖) (c : ℂ) :
    Tendsto (fun z => z * f z + c) (cobounded ℂ) (cobounded ℂ) := by
  apply tendsto_norm_atTop_iff_cobounded.mp
  apply tendsto_atTop.2
  intro b
  filter_upwards [h,tendsto_norm_cobounded_atTop.eventually_ge_atTop (b + ‖c‖)] with z hz hzb
  have e : ‖z‖ * ‖f z‖ ≤ ‖z * f z + c‖ + ‖c‖ := by
    simpa only [add_sub_cancel_right,norm_mul] using norm_sub_le (z * f z + c) c
  have l : ‖z‖ ≤ ‖z‖ * ‖f z‖ := le_mul_of_one_le_right (norm_nonneg z) hz
  linarith only [e,l,hzb]

theorem large (hf : Horner n f) : ∀ᶠ z in cobounded ℂ, 1 ≤ ‖f z‖ := by
  induction hf with
  | one => exact Eventually.of_forall fun _ => by simp
  | step _ c ih =>
    exact (tendsto_norm_atTop_iff_cobounded.mpr (growth ih c)).eventually_ge_atTop 1

theorem root (hf : Horner n f) (c : ℂ) : ∃ r : ℂ, r * f r + c = 0 := by
  by_contra! h
  have ha := (hf.step c).diff.inv h
  have e : (0 * f 0 + c)⁻¹ = 0 := by
    apply ha.apply_eq_of_tendsto_cocompact 0
    rw [← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded.comp (growth hf.large c)
  exact inv_ne_zero (h 0) e

/-- Dividing z f(z) − r f(r) by z − r preserves the leading coefficient
and produces a polynomial of the degree of f. -/
theorem divide (hf : Horner n f) (r : ℂ) :
    ∃ g : ℂ → ℂ, Horner n g ∧ ∀ z, z * f z - r * f r = (z-r) * g z := by
  induction hf with
  | one => exact ⟨_,one,fun _ => by ring⟩
  | @step n f hf c ih =>
    obtain ⟨g,hg,e⟩ := ih
    refine ⟨_,hg.step (r * f r + c),fun z => ?_⟩
    calc
      _ = z * (z * f z - r * f r) + (z-r) * (r * f r + c) := by ring
      _ = _ := by rw [e]; ring

theorem count (hf : Horner n f) (hs : ∀ z, f z = 0 → deriv f z ≠ 0) :
    {z | f z = 0}.Finite ∧ {z | f z = 0}.ncard = n := by
  induction n generalizing f with
  | zero => cases hf; simp
  | succ n ih =>
    cases hf with
    | @step _ f hf c =>
      obtain ⟨r,hr⟩ := hf.root c
      obtain ⟨g,hg,e⟩ := hf.divide r
      have fac : (fun z => z * f z + c) = (fun z => (z-r) * g z) := by
        funext z
        rw [← e z,show c = -(r * f r) by exact eq_neg_of_add_eq_zero_right hr]
        ring
      rw [fac] at hs ⊢
      have d (z : ℂ) : deriv (fun w => (w-r) * g w) z = g z + (z-r) * deriv g z := by
        simpa using (((hasDerivAt_id' z).sub_const r).mul (hg.diff z).hasDerivAt).deriv
      have nz : r ∉ {z | g z = 0} := by simpa [d] using hs r (by simp)
      have sg : ∀ z, g z = 0 → deriv g z ≠ 0 := by
        intro z hz hd
        exact hs z (by simp [hz]) (by rw [d,hz,hd]; ring)
      have eq : {z | (z-r) * g z = 0} = insert r {z | g z = 0} := by
        ext z
        simp [mul_eq_zero,sub_eq_zero]
      obtain ⟨fin,num⟩ := ih hg sg
      rw [eq,ncard_insert_of_not_mem nz fin,num]
      exact ⟨fin.insert _,rfl⟩

#print axioms count
end Horner
end
end Bolza.Geo.Quintic
