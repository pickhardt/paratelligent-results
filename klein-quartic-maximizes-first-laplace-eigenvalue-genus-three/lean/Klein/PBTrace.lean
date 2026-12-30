import NRMultiplicity
import NCHolomorphic

/-! A trace test for a nonzero harmonic field. The two real coordinates of
a canonical product are the product and its imaginary multiple. Only the
diagonal entries of pullback on this basis enter the test. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset ComplexTest Symmetry
open Symmetry.Canonical (quad)
open ComplexColumn (item)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 26000

variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ}

/-- The real basis associated to the six quadratic monomials. Pullback by a
reversing map sends the imaginary multiple to minus the imaginary multiple. -/
structure CanonicalBasis (a : Triangulation H μ ν g) (d : Trivialization μ) where
  special : Symmetry.Canonical.Special
  basis : _root_.Basis (Fin 6 × Bool) ℝ (harmonicSpace d)
  stable : ∀ (k : Symmetry.G) (i : Fin 6 × Bool), (fun x => (basis i).val (a.move slides k x)) ∈ harmonicSpace d
  action : ∀ (k : Symmetry.G) (i : Fin 6 × Bool), basis.coord i ⟨_, stable k i⟩ =
    let z := quad (special.A (item k)) i.1 i.1
    if i.2 then (z * (if (item k).sign then Complex.I else -Complex.I)).im else z.re

namespace CanonicalBasis
variable {a : Triangulation H μ ν g} {d : Trivialization μ} (c : CanonicalBasis a d)

def finite : FiniteDimensional ℝ (harmonicSpace d) :=
  FiniteDimensional.of_fintype_basis c.basis

include c in
theorem dimension : Module.finrank ℝ (harmonicSpace d) ≤ 12 := by
  rw [Module.finrank_eq_card_basis c.basis]
  simp

def pull (k : Symmetry.G) (i : Fin 6 × Bool) : harmonicSpace d :=
  ⟨_, c.stable k i⟩

theorem trace (k : Symmetry.G) :
    c.special.chi k = ∑ i, c.basis.coord i (c.pull k i) := by
  rw [Fintype.sum_prod_type]
  unfold pull
  simp only [c.action, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
  unfold Symmetry.Canonical.Special.chi Symmetry.Canonical.System.realTrace
  apply sum_congr rfl
  intro i _
  exact add_comm _ _

include c in
theorem nonzero : ∃ (f : S → ℂ) (s : SixIndex),
    (∀ k, (fun x => f (a.move slides k x)) ∈ harmonicSpace d) ∧
    (fun x => ∑ k, (Fano.six true).R k s s • f (a.move slides k x)) ≠ (0 : S → ℂ) := by
  by_contra h
  have zero (i : Fin 6 × Bool) (s : SixIndex) :
      ∑ k, (Fano.six true).R k s s • c.pull k i = 0 := by
    have eq : (fun x => ∑ k, (Fano.six true).R k s s • (c.basis i).val (a.move slides k x))
        = (0 : S → ℂ) := by
      by_contra ne
      exact h ⟨c.basis i, s, fun k => c.stable k i, ne⟩
    apply Subtype.ext
    funext x
    simpa [Submodule.coe_sum, Finset.sum_apply, pull] using congrFun eq x
  have entry (i : Fin 6 × Bool) (s : SixIndex) :
      ∑ k, c.basis.coord i (c.pull k i) * (Fano.six true).R k s s = 0 := by
    simpa only [map_sum, map_smul, smul_eq_mul, map_zero, mul_comm] using
      congrArg (c.basis.coord i) (zero i s)
  have vanishes : (∑ k, c.special.chi k * ∑ s, (Fano.six true).R k s s) = 0 := by
    simp only [c.trace, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro s _
    rw [sum_comm]
    exact sum_eq_zero fun i _ => entry i s
  have p := c.special.multiplicity true
  rw [vanishes, zero_div] at p
  exact zero_ne_one p

#print axioms nonzero
#print axioms dimension
end CanonicalBasis
end
end Klein.Stability.Tiles.Triangulation
