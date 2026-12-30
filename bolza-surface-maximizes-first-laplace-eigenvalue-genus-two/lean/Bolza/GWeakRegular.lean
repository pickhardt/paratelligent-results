import GWeakAbsolute
import GWeakStrong

/-! # From a smooth elliptic estimate to continuity of the weak solution

On a closed surface the L² elliptic estimate combined with the embedding
H² ⊂ C⁰ gives a uniform bound for a smooth solution in terms of the L² norm
of its source. Apply this estimate only to smooth functions. Finite spectral
sums approximate arbitrary L² data. The corresponding smooth solutions
converge uniformly, and self-adjointness identifies their limit in L².
-/
namespace Bolza.Green
open MeasureTheory Quasi.Surface Filter Topology
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] {μ : Measure X} {p : X → ℂ → X}

/-- The smooth H² estimate followed by the two-dimensional Sobolev embedding. -/
def EllipticEstimate (μ : Measure X) (p : X → ℂ → X) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ u : C(X,ℝ), C2 p u → ∀ f : Lp ℝ 2 μ,
    (f : X → ℝ) =ᵐ[μ] (fun x => lap p u x + 2*u x) → ‖u‖ ≤ K*‖f‖

variable [IsFiniteMeasure μ] (s : Resolution μ p)
local notation "j" => ContinuousMap.toLp 2 μ ℝ

include s in
theorem gradientGraph_regular
    (hm : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)
    (estimate : EllipticEstimate μ p) (f : Lp ℝ 2 μ) :
    ∃ v : C(X,ℝ), j v = ((gradientGraph μ p).solve (f,0)).1 := by
  obtain ⟨K,hK,bound⟩ := estimate
  obtain ⟨g,u,hg,hu⟩ := Strong.approximate s f
  have c : CauchySeq u := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hg.cauchySeq (ε/K) (div_pos hε hK)
    refine ⟨N,?_⟩
    intro m hm n hn
    have d := (hu m).sub (hu n)
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (bound _ d.smooth _ d.shifted) ?_
    rw [mul_comm,← lt_div_iff₀ hK,← dist_eq_norm]
    exact hN m hm n hn
  obtain ⟨v,hv⟩ := cauchySeq_tendsto_of_complete c
  refine ⟨v,ext_inner_right ℝ ?_⟩
  intro w
  let D := gradientGraph μ p
  have e (n : ℕ) : ⟪j (u n),w⟫_ℝ = ⟪g n,(D.solve (w,0)).1⟫_ℝ := by
    rw [(hu n).weak s.calculus hm]
    exact (D.adjoint (g n) w).symm
  have t : Tendsto (fun n => j (u n)) atTop (𝓝 (j v)) := ((j).continuous.tendsto v).comp hv
  have a : Tendsto (fun n => ⟪j (u n),w⟫_ℝ) atTop (𝓝 ⟪j v,w⟫_ℝ) :=
    t.inner tendsto_const_nhds
  rw [← D.adjoint f w]
  exact tendsto_nhds_unique (a.congr e) (hg.inner tendsto_const_nhds)

include s in
theorem gradientGraph_elliptic (center : ∀ y, p y 0 = y)
    (hm : ∀ᶠ z in 𝓝 (0:ℂ), Measurable fun x => p x z)
    (estimate : EllipticEstimate μ p) : (gradientGraph μ p).Domain :=
  gradientGraph_domain μ p center (fun f => gradientGraph_regular s hm estimate (j f))

#print axioms gradientGraph_regular
#print axioms gradientGraph_elliptic
end
end Bolza.Green
