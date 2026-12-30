import ProjAuxSpan
import ProjAuxCross

/-! # Exclusion of the two lowest positive spectral clusters

The projected raw columns span the target eigenspace. The auxiliary
pair only needs the exact generator laws for its glued components. -/
namespace Bolza.Quasi.Cluster
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lam : ℕ → ℝ} {v : Fin 2 → H} (s : Cluster lam)
    (b : Spectrum H) (a : EAction v)

include s in
theorem auxiliary_first {t : Fin 3 → H} (w : TAction t)
    (ha : a.A = w.A) (hb : a.B = w.B) (hc : a.c ≠ 0)
    (p : b.Block lam w.A) (q : b.Block lam w.B)
    (nz : ∃ j, ⟪b.fn 1,t j⟫_ℝ ≠ 0)
    (i : Fin 2) (k : ℕ) (l : 1 ≤ k) (r : k < 4) : ⟪b.fn k,v i⟫_ℝ = 0 := by
  let P := firstP lam b
  let h := w.project P (s.commute b w.A p) (s.commute b w.B q)
  have survive : ∃ j, P (t j) ≠ 0 := by
    obtain ⟨j,ne⟩ := nz
    refine ⟨j,fun z => ne ?_⟩
    have e := s.first_coeff b (t j) 1
    change firstP lam b (t j) = 0 at z
    rw [if_pos (show withZero lam 1 = lam 0 from rfl),z,inner_zero_right] at e
    exact e.symm
  refine b.window_orthogonal (fun j => P (t j)) (norm_nonneg _) h.scalar survive 1 ?_
    (v i) (a.orthogonal_triple h ha hb hc i) k l r
  intro j m hm
  have ne : m ∉ firstSet lam := by
    simp only [firstSet,Finset.mem_filter,Finset.mem_Icc]
    omega
  rw [show P = firstP lam b from rfl,firstP,b.select_coeff,if_neg ne]

include s in
theorem auxiliary_second {u : Fin 4 → H} (w : UAction u)
    (ha : a.A.trans a.A = w.A)
    (p : b.Block lam w.A) (q : b.Block lam w.B) (f : b.Block lam w.R)
    (nz : ∃ j, ⟪b.fn 4,u j⟫_ℝ ≠ 0)
    (i : Fin 2) (k : ℕ) (l : 4 ≤ k) (r : k < 8) : ⟪b.fn k,v i⟫_ℝ = 0 := by
  let P := secondP lam b
  let h := w.project P (s.commute_second b w.A p) (s.commute_second b w.B q)
    (s.commute_second b w.R f)
  have survive : ∃ j, P (u j) ≠ 0 := by
    obtain ⟨j,ne⟩ := nz
    refine ⟨j,fun z => ne ?_⟩
    have e := s.second_coeff b (u j) 4
    change secondP lam b (u j) = 0 at z
    rw [if_pos (show withZero lam 4 = lam 3 from rfl),z,inner_zero_right] at e
    exact e.symm
  refine b.window_orthogonal (fun j => P (u j)) (norm_nonneg _) h.scalar survive 4 ?_
    (v i) (a.orthogonal_quartet h ha i) k l r
  intro j m hm
  have ne : m ∉ secondSet lam := by
    simp only [secondSet,Finset.mem_filter,Finset.mem_Icc]
    omega
  rw [show P = secondP lam b from rfl,secondP,b.select_coeff,if_neg ne]

#print axioms auxiliary_first
#print axioms auxiliary_second
end
end Bolza.Quasi.Cluster
