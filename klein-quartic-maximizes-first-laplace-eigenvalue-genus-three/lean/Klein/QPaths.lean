import QExpand
import QHHolo

/-! First derivatives in projective charts. The scalar relating two lifts
is inferred in an affine patch and need not come with a derivative. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset ComplexTest
open Symmetry.Canonical ComplexColumn
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2550000
set_option maxRecDepth 26000
variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ}
  {a : Triangulation H μ ν g} {d : Trivialization μ}

def SamePoint (p q : Triple) := ∃ r : ℂ, r ≠ 0 ∧ p = r • q

def Velocity (f : ℝ → Triple) (v : Triple) :=
  ∀ j, HasDerivAt (fun t => f t j) (v j) 0

namespace Velocity
variable {f h : ℝ → Triple} {u v : Triple}
theorem orient (hf : Velocity f v) (e : Bool) :
    Velocity (fun t => orientTriple e (f t)) (orientTriple e v) := by
  intro i
  exact (direct e).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    (0:ℝ) (hf i)

theorem linear (hf : Velocity f v) (A : M) :
    Velocity (fun t => paint A (f t)) (paint A v) := by
  intro i
  exact HasDerivAt.sum (fun j _ => (hf j).const_mul (A i j))

theorem related (hf : Velocity f u) (hh : Velocity h v) (hn : h 0 ≠ 0)
    (same : ∀ᶠ t in 𝓝 (0:ℝ), SamePoint (f t) (h t)) :
    ∃ a b : ℂ, a ≠ 0 ∧ f 0 = a • h 0 ∧ u = a • v + b • h 0 := by
  obtain ⟨i,hi⟩ : ∃ i, h 0 i ≠ 0 := by
    by_contra! hn'
    exact hn (funext hn')
  let c (t : ℝ) := f t i / h t i
  have dc : HasDerivAt c (_root_.deriv c 0) 0 := ((hf i).div (hh i) hi).differentiableAt.hasDerivAt
  have rel : ∀ᶠ t in 𝓝 (0:ℝ), c t ≠ 0 ∧ f t = c t • h t := by
    filter_upwards [same,(hh i).continuousAt.eventually_ne hi] with t ht hne
    obtain ⟨r,hr,er⟩ := ht
    have cc : c t = r := by unfold c; rw [er,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hne]
    rw [cc]
    exact ⟨hr,er⟩
  refine ⟨c 0,_root_.deriv c 0,rel.self_of_nhds.1,rel.self_of_nhds.2,?_⟩
  funext j
  have d := dc.mul (hh j)
  rw [add_comm] at d
  apply (hf j).unique
  refine d.congr_of_eventuallyEq ?_
  filter_upwards [rel] with t ht using congrFun ht.2 j
end Velocity

theorem conjugate_triple (p : Triple) : orientTriple false p = conjugate p := rfl
theorem direct_triple (p : Triple) : orientTriple true p = p := rfl

theorem turned {p v : Triple} (h : Tangent p v) (e : Bool) :
    Tangent (orientTriple e p) (orientTriple e v) := by
  cases e
  · exact h.conj_tangent
  · exact h

theorem turned_value {p v : Triple} (h : Tangent p v) (e : Bool) :
    canonical (orientTriple e p) (orientTriple e v) =
      orientTriple e (canonical p v) := by
  cases e
  · exact h.conj_value
  · rfl

theorem along_curve {p : ℂ → Triple} {z : ℂ}
    (hp : ∀ i, DifferentiableAt ℂ (fun w => p w i) z)
    {f : ℝ → ℂ} {b : ℂ} (hz : f 0 = z) (df : HasDerivAt f b 0) :
    Velocity (fun t => p (f t)) (b • velocity p z) := by
  intro j
  rw [Pi.smul_apply,smul_eq_mul,mul_comm]
  subst z
  exact (hp j).hasDerivAt.complexToReal_fderiv.comp_hasDerivAt 0 df

#print axioms Velocity.related
end
end Klein.Stability.Tiles.Triangulation
