import QRCompare
/-! Residue conditions for the two affine ends of the canonical model.
At P, the pole-cleared product with the third section is denoted by A.
At Q, the pole-cleared product with the second section is B. A single
evaluation and the first five Taylor coefficients of A suffice. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset ComplexTest Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 28000
open Symmetry.Canonical Jets
variable {S : Type} [MeasurableSpace S] [TopologicalSpace S] {μ : Measure S} {b : Trivialization μ}

structure PrincipalParts (b : Trivialization μ) where
  P : Flex
  Q : Flex
  localP : harmonicSpace b →ₗ[ℝ] Jets.F
  localQ : harmonicSpace b →ₗ[ℝ] Jets.F
  eval : harmonicSpace b →ₗ[ℝ] ℂ
  holoP : ∀ q, Hol (localP q)
  holoQ : ∀ q, Hol (localQ q)
  compact : ∀ (q : harmonicSpace b) (f g : Jets.F), Hol f → Hol g →
    (∀ᶠ t in 𝓝 (0:ℂ), localP q t = canonical (P.P t) (velocity P.P t) 0 ^ 2 * f t) →
    (∀ᶠ t in 𝓝 (0:ℂ), localQ q t = canonical (Q.Q t) (velocity Q.Q t) 0 ^ 2 * g t) →
    eval q = 0 → q = 0
  residue : ∀ (q : harmonicSpace b) (j : Fin 3) (f g : Jets.F), Hol f → Hol g →
    (∀ᶠ t in 𝓝 (0:ℂ), f t * canonical (P.P t) (velocity P.P t) 0 ^ 2 = t^6 * localP q t * canonical (P.P t) (velocity P.P t) j) →
    (∀ᶠ t in 𝓝 (0:ℂ), g t * canonical (Q.Q t) (velocity Q.Q t) 0 ^ 2 = t^2 * localQ q t * canonical (Q.Q t) (velocity Q.Q t) j) →
    coeff 5 f + coeff 1 g = 0

namespace PrincipalParts
variable (p : PrincipalParts b)

def A (q : harmonicSpace b) (t : ℂ) := p.P.weightP t * p.localP q t
def B (q : harmonicSpace b) (t : ℂ) := p.Q.weightQ t * p.localQ q t

theorem a (q : harmonicSpace b) : Hol (p.A q) := p.P.weightP_holo.fun_mul (p.holoP q)
theorem bH (q : harmonicSpace b) : Hol (p.B q) := p.Q.weightQ_holo.fun_mul (p.holoQ q)

theorem law (q : harmonicSpace b) (j : Fin 3) :
    coeff 5 (fun t => p.P.P t j * p.A q t) + coeff 1 (fun t => p.Q.Q t j * p.B q t) = 0 := by
  apply p.residue q j
  · apply AnalyticAt.fun_mul _ (p.a q)
    fin_cases j
    · exact p.P.holo
    · exact analyticAt_id
    · exact analyticAt_const
  · apply AnalyticAt.fun_mul _ (p.bH q)
    fin_cases j
    · exact analyticAt_id
    · exact analyticAt_const
    · exact p.Q.holo
  · filter_upwards [p.P.clearP,p.P.coefficients] with t h e
    rw [e.1,Pi.smul_apply,smul_eq_mul,Pi.smul_apply,smul_eq_mul]
    change _ * p.P.first t ^ 2 = _
    unfold A
    linear_combination p.P.P t j * p.localP q t * h
  · filter_upwards [p.Q.clearQ,p.Q.coefficients] with t h e
    rw [e.2,Pi.smul_apply,smul_eq_mul,Pi.smul_apply,smul_eq_mul]
    change _ * p.Q.second t ^ 2 = _
    unfold B
    linear_combination p.Q.Q t j * p.localQ q t * h

/-- With five terms zero, the first residue condition eliminates the double
pole at Q. The next condition eliminates the simple pole there. The last
condition eliminates the simple pole at P. -/
theorem poles (q : harmonicSpace b) (h : ∀ i < 5, coeff i (p.A q) = 0) :
    coeff 5 (p.A q) = 0 ∧ ∀ i < 2, coeff i (p.B q) = 0 := by
  obtain ⟨g,hg,eq⟩ := divide 5 (p.a q) h
  have j : coeff 5 (fun t => p.P.x t * p.A q t) = 0 := by
    have e : (fun t => p.P.x t * p.A q t) =
        (fun t => t^(5+1) * (dslope p.P.x 0 t * g t)) := by
      funext t
      rw [eq, Jets.split p.P.x t,p.P.at_zero]
      ring
    rw [e]
    exact vanishing 5 ((Jets.step p.P.holo).fun_mul hg)
  have x := p.law q 0
  change coeff 5 (fun t => p.P.x t * p.A q t) + coeff 1 (fun t => t * p.B q t) = 0 at x
  rw [j,zero_add,coeff,shift (p.bH q)] at x
  have y := p.law q 1
  change coeff 5 (fun t => t * p.A q t) + coeff 1 (fun t => 1 * p.B q t) = 0 at y
  simp only [one_mul] at y
  rw [coeff,shift (p.a q),h 4 (by decide),zero_add] at y
  have k : ∀ i < 2, coeff i (p.B q) = 0 := by
    intro i hi
    interval_cases i <;> assumption
  obtain ⟨f,hf,ef⟩ := divide 2 (p.bH q) k
  have m : coeff 1 (fun t => p.Q.x t * p.B q t) = 0 := by
    have e : (fun t => p.Q.x t * p.B q t) =
        (fun t => t^(1+1) * (p.Q.x t * f t)) := by
      funext t
      rw [ef]
      ring
    rw [e]
    exact vanishing 1 (p.Q.holo.fun_mul hf)
  have z := p.law q 2
  change coeff 5 (fun t => 1 * p.A q t) + coeff 1 (fun t => p.Q.x t * p.B q t) = 0 at z
  simp only [one_mul,m,add_zero] at z
  exact ⟨z,k⟩

end PrincipalParts
#print axioms PrincipalParts.poles
end
end Klein.Stability.Tiles.Triangulation
