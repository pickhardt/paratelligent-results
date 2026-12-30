import FourteenColumnPolar
import RealBranchRoots

/-! Factorization from the already proved Horner division lemma.
No simple-root hypothesis is needed for the column bound. -/
namespace Bolza.Column
open MeasureTheory Set Geo.Quintic
noncomputable section
set_option maxHeartbeats 1200000

private theorem factorize {n : ℕ} {f : ℂ → ℂ} (hf : Horner n f) :
    ∃ z : Fin n → ℂ, ∀ x, f x = ∏ i, (x - z i) := by
  induction n generalizing f with
  | zero =>
    cases hf
    exact ⟨Fin.elim0, fun _ => by simp⟩
  | succ n ih =>
    cases hf with
    | @step _ f hf c =>
      obtain ⟨r,hr⟩ := hf.root c
      obtain ⟨g,hg,e⟩ := hf.divide r
      obtain ⟨z,hz⟩ := ih hg
      refine ⟨Fin.cons r z, fun x => ?_⟩
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      rw [← hz,← e x,show c = -(r * f r) by exact eq_neg_of_add_eq_zero_right hr]
      ring

theorem roots {p : Quintic} (h : ∀ x : ℂ, p.eval x = 0 → ‖x‖ ≤ 1) :
    ∃ z : Fin 5 → ℂ, (∀ x, p.eval x = ∏ i, (x - z i)) ∧ (∀ i, ‖z i‖ ≤ 1) := by
  have q : Horner 5 p.eval := by
    convert (((((Horner.one.step 0).step p.b).step p.c).step p.d).step p.e) using 1
    funext x
    unfold Quintic.eval
    ring
  obtain ⟨z,f⟩ := factorize q
  refine ⟨z,f,fun i => h (z i) ?_⟩
  rw [f]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)

theorem Polar.of_unit {p : Quintic} {α β : ℂ} {M : ℝ}
    (h : ∀ x : ℂ, p.eval x = 0 → ‖x‖ ≤ 1)
    (hi : IntegrableOn (polarWeight p α β) (Ioi 0))
    (hm : M = ∫ r in Ioi (0:ℝ), polarWeight p α β r) : Polar p α β M :=
  ⟨roots h,hi,hm⟩

#print axioms Polar.of_unit
end
end Bolza.Column
