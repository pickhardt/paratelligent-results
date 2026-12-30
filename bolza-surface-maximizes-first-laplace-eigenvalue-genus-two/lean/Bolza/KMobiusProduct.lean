import RealBranch
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! # Six branch factors of a quintic

Synthetic division splits the monic expression into five distinct
linear factors. In homogeneous coordinates infinity contributes the
sixth factor, the second coordinate.
-/
namespace Bolza.Geo
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 17000

private theorem factors {n : ℕ} {f : ℂ → ℂ} (hf : Quintic.Horner n f)
    (hs : ∀ z, f z = 0 → deriv f z ≠ 0) :
    ∃ S : Finset ℂ, S.card = n ∧ ∀ z, f z = ∏ r ∈ S, (z-r) := by
  classical
  induction n generalizing f with
  | zero =>
    cases hf
    exact ⟨∅,rfl,by simp⟩
  | succ n ih =>
    cases hf with
    | @step _ g hg c =>
      obtain ⟨r,hr⟩ := hg.root c
      obtain ⟨q,hq,e⟩ := hg.divide r
      have fac : (fun z => z * g z + c) = (fun z => (z-r) * q z) := by
        funext z
        rw [← e z,show c = -(r * g r) by exact eq_neg_of_add_eq_zero_right hr]
        ring
      rw [fac] at hs ⊢
      have d (z : ℂ) : deriv (fun w => (w-r) * q w) z = q z + (z-r) * deriv q z := by
        simpa using (((hasDerivAt_id' z).sub_const r).mul (hq.diff z).hasDerivAt).deriv
      have nz : q r ≠ 0 := by simpa [d] using hs r (by simp)
      have sq : ∀ z, q z = 0 → deriv q z ≠ 0 := by
        intro z hz hd
        exact hs z (by simp [hz]) (by rw [d,hz,hd]; ring)
      obtain ⟨S,card,fact⟩ := ih hq sq
      have notin : r ∉ S := by
        intro mem
        exact nz ((fact r).trans (Finset.prod_eq_zero mem (sub_self r)))
      refine ⟨insert r S,by rw [Finset.card_insert_of_not_mem notin,card],fun z => ?_⟩
      rw [Finset.prod_insert notin, ← fact z]

def branchLine : Option ℂ → ℂ → ℂ → ℂ
  | none, _, y => y
  | some r, x, y => x-r*y

theorem Quintic.branch_factors (P : Quintic) :
    ∃ S : Finset (Option ℂ), (↑S : Set (Option ℂ)) = P.branch ∧
      ∀ x y : ℂ, y ≠ 0 → (∏ r ∈ S, branchLine r x y) = y^6 * P.f (x/y) := by
  classical
  obtain ⟨R,card,g⟩ := factors P.horner P.simple
  have roots : {z | P.f z = 0} = (↑R : Set ℂ) := by
    ext z
    simp [g,Finset.prod_eq_zero_iff,sub_eq_zero]
  have no : none ∉ R.image some := by simp
  refine ⟨insert none (R.image some),?_,fun x y hy => ?_⟩
  · simp [Quintic.branch,roots]
  rw [Finset.prod_insert no,Finset.prod_image (Option.some_injective ℂ).injOn]
  have e (r : ℂ) : branchLine (some r) x y = y * (x/y-r) := by
    rw [branchLine,mul_sub,mul_div_cancel₀ _ hy,mul_comm y r]
  simp only [branchLine.eq_1,e,Finset.prod_mul_distrib,Finset.prod_const,card,g]
  ring

#print axioms Quintic.branch_factors
end
end Bolza.Geo
