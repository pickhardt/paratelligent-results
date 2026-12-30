import QRResidue

/-! Dimension bound from one evaluation and five coefficients of one germ.
All coefficient maps are constructed by differentiation at zero. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset ComplexTest Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 28000
open Symmetry.Canonical Jets
variable {S : Type} [MeasurableSpace S] [TopologicalSpace S] {μ : Measure S} {b : Trivialization μ}

namespace PrincipalParts
variable (p : PrincipalParts b)

theorem uniqueness (q : harmonicSpace b) (h : ∀ i < 5, coeff i (p.A q) = 0) (e : p.eval q = 0) :
    q = 0 := by
  obtain ⟨h5,hB⟩ := p.poles q h
  obtain ⟨f,hf,ef⟩ := divide 6 (p.a q) (by
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with t|rfl
    · exact h i t
    · exact h5)
  obtain ⟨g,hg,eg⟩ := divide 2 (p.bH q) hB
  refine p.compact q (fun t => f t / p.P.lam t) (fun t => g t / p.Q.lam t)
    (hf.fun_div p.P.lam_holo p.P.unit.self_of_nhds)
    (hg.fun_div p.Q.lam_holo p.Q.unit.self_of_nhds) ?_ ?_ e
  · filter_upwards [p.P.clearP,p.P.unit,p.P.invertible,p.P.coefficients] with t s w k dx
    rw [dx.1]
    change _ = p.P.first t ^ 2 * _
    have ne : p.P.weightP t ≠ 0 := neg_ne_zero.mpr (mul_ne_zero k.1 (pow_ne_zero _ k.2))
    apply mul_left_cancel₀ ne
    rw [← mul_assoc _ (_ ^ 2) _,s,← mul_div_assoc,eq_div_iff w]
    have a : p.P.weightP t * p.localP q t = t ^ 6 * f t := ef t
    rw [a]
    ring
  · filter_upwards [p.Q.clearQ,p.Q.unit,p.Q.invertible,p.Q.coefficients] with t s w k dx
    rw [dx.2]
    change _ = p.Q.second t ^ 2 * _
    have ne : p.Q.weightQ t ≠ 0 := neg_ne_zero.mpr k.1
    apply mul_left_cancel₀ ne
    rw [← mul_assoc _ (_ ^ 2) _,s,← mul_div_assoc,eq_div_iff w]
    have a : p.Q.weightQ t * p.localQ q t = t ^ 2 * g t := eg t
    rw [a]
    ring

def records : harmonicSpace b →ₗ[ℝ] ((Fin 5 → ℂ) × ℂ) where
  toFun q := (fun i => coeff i.val (p.A q), p.eval q)
  map_add' q r := by
    have h : p.A (q+r) = p.A q + p.A r := by
      funext t
      simp [A,mul_add]
    apply Prod.ext
    · funext i
      exact (congrArg (coeff i.val) h).trans (Jets.add _ (p.a q) (p.a r))
    · exact map_add _ _ _
  map_smul' c q := by
    have h : p.A (c • q) = c • p.A q := by
      funext t
      simp [A, mul_left_comm]
    apply Prod.ext
    · funext i
      exact (congrArg (coeff i.val) h).trans (Jets.smul _ (p.a q) c)
    · exact map_smul _ _ _

theorem injective : Function.Injective p.records := by
  intro x y h
  have t : p.records (x-y) = 0 := (map_sub _ _ _).trans (sub_eq_zero.mpr h)
  exact sub_eq_zero.mp (p.uniqueness _ (fun i hi => congrFun (congrArg Prod.fst t) ⟨i,hi⟩)
    (congrArg Prod.snd t))

def finite : FiniteDimensional ℝ (harmonicSpace b) :=
  FiniteDimensional.of_injective p.records p.injective

include p in
theorem bound : Module.finrank ℝ (harmonicSpace b) ≤ 12 := by
  have i := LinearMap.finrank_le_finrank_of_injective p.injective
  have two : Module.finrank ℝ ℂ = 2 := by
    rw [Module.finrank_eq_card_basis Complex.basisOneI,Fintype.card_fin]
  rw [Module.finrank_prod,Module.finrank_pi_fintype] at i
  simpa [two] using i

end PrincipalParts
#print axioms PrincipalParts.finite
#print axioms PrincipalParts.bound
end
end Klein.Stability.Tiles.Triangulation
