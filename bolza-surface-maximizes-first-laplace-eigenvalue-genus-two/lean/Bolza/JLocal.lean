import JLocalJet
import JLocalScalar

/-! # The holomorphic ladder in the centered disk

Induct on the number of raising steps while keeping all pure derivatives
at each center. The first derivative gives the next coefficient. The full
family of derivatives propagates because the connection contributes zero
to every pure jet. -/
namespace Bolza.Crossing.DiskOps
open MeasureTheory Poincare Poincare.Center Complex Metric Filter Topology
open scoped ContDiff ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000


variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
  {p : X → ℂ → X} {c : Tube.Centered p} (a : OneForm c)

theorem jet_hol : L c 1 a.value = 0 := by
  funext x
  rw [L,one,bar_hol (a.hol x 0 (mem_ball_self one_pos)).differentiableAt,neg_zero]
  rfl

private def coeff (n : ℕ) (x : X) := repeated (diskForm c a.value x) n 0

private theorem all_jets (n : ℕ) :
    Reg c ∞ (n+1) (coeff a n) ∧
    ∀ x k, pureAt k (localF c (n+1) (coeff a n) x) = coeff a (n+k) x := by
  induction n with
  | zero =>
    have e : coeff a 0 = a.value := by
      funext x
      exact diskForm_zero c a.value x
    refine ⟨fun x => ?_,fun x k => ?_⟩
    · rw [e,one]
      exact (a.hol x 0 (mem_ball_self one_pos)).contDiffAt.restrict_scalars ℝ
    · rw [e,one,pureAt_analytic (a.hol x 0 (mem_ball_self one_pos)),Nat.zero_add]
      rfl
  | succ n ih =>
    have e : coeff a (n+1) = R c (n+1) (coeff a n) := by
      funext x
      exact (ih.2 x 1).symm
    have h₁ : Reg c 1 (n+1) (coeff a n) := fun x => (ih.1 x).of_le (by simp)
    refine ⟨?_,fun x k => ?_⟩
    · rw [e]
      exact Reg.up (k:=∞) ih.1
    · rw [e,pureAt_congr (h₁.raise_chart x),pureAt_raise (ih.1 x),ih.2 x (k+1),
        show n+(k+1) = n.succ+k by omega]

theorem jet_reg (n : ℕ) :
    Reg c ∞ (n+1) (fun x => repeated (diskForm c a.value x) n 0) :=
  (all_jets a n).1

theorem jet_next (n : ℕ) :
    R c (n+1) (fun x => repeated (diskForm c a.value x) n 0) =
    (fun x => repeated (diskForm c a.value x) (n+1) 0) := by
  funext x
  exact (all_jets a n).2 x 1

#print axioms jet_next
#print axioms jet_hol
#print axioms jet_reg
end
end Bolza.Crossing.DiskOps

