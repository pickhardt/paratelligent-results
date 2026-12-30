import FifteenCurve
import FifteenEllipse

/-! # Analytic and geometric hypotheses on a compactified quintic

The scalar gap is the least member of a positive spectral sequence.
The two limits are the ordinary partial sums in Kravchuk–Mazáč–Pal
(180) and (181), with n=1 and two one-forms, after indexing by i=p−2.
Both the angular tests and the spectral sums refer to the same jets.
-/
namespace Bolza.Crossing
open ChartTensor MeasureTheory Filter Topology Finset
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000

structure Expansion {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} (P : JetPair ν) (d : ℝ) where
  σ : ℕ → ℝ
  Q : ℕ → ℝ
  T : ℕ → ℝ
  first : σ 0 = d
  sorted : Monotone σ
  unbounded : Tendsto σ atTop atTop
  q_nonneg : ∀ k, 0 ≤ Q k
  t_nonneg : ∀ k, 0 ≤ T k
  mixed : ∀ i, i < 40 →
    Tendsto (fun n => ∑ k ∈ range n, F i (σ k) * (Q k - T k / 2)) atTop (𝓝 (P.H i - F i 0))
  trace : ∀ i, i < 40 →
    Tendsto (fun n => ∑ k ∈ range n, F i (σ k) * T k) atTop (𝓝 ((eps i : ℝ) * P.H i))

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {P : JetPair ν} {d : ℝ}

theorem Expansion.ordered (e : Expansion P d) : Ordered F P.H d e.σ e.Q e.T :=
  ⟨P.H_nonneg,fun k => e.first.symm.le.trans (e.sorted (Nat.zero_le k)),e.unbounded,e.q_nonneg,
    e.t_nonneg,e.mixed,e.trace⟩

theorem Expansion.spectral (e : Expansion P d) : Spectral d (P.H 0) P.third P.fifth :=
  e.ordered.spectral rfl P.H_three P.H_five

theorem Expansion.caps [IsProbabilityMeasure ν] (e : Expansion P d) (high : 3.838886 ≤ d)
    (hn : ∀ α, (∫ x, ‖P.u α 0 x‖ ^ 2 ∂ν) = 1) :
    (∫ x, (P.U x-2)^2 ∂ν) < 0.005526739 ∧
      (P.third/0.102803)^2 + (P.fifth/7.809937)^2 < 1 := by
  rw [← P.variance_of_normalized hn]
  exact ⟨e.ordered.variance_cap high,e.ordered.ellipse high P.H_three P.H_five⟩

/-- Only the radial pushforward and rotations of projective test functions
are used from the area formula for the double cover. -/
structure AreaLaw (P : JetPair ν) : Prop where
  measurable : ∀ i, Measurable (P.u i 0)
  radial : ∀ g : ℝ → ℝ, Continuous g →
    (∫ x, P.rho x * g (‖P.direction 1 x‖^2) ∂ν) = ∫ t in (0:ℝ)..1, g t
  rotate : ∀ (g : ℂ → ℂ → ℂ), Continuous (Function.uncurry g) →
    (∀ a : ℂ, ‖a‖ = 1 → ∀ z w, g (a*z) (a*w) = g z w) →
    ∀ b : ℂ, ‖b‖ = 1 →
      (∫ x, (P.rho x:ℂ) * g (P.direction 0 x) (b * P.direction 1 x) ∂ν) =
        ∫ x, (P.rho x:ℂ) * g (P.direction 0 x) (P.direction 1 x) ∂ν

theorem AreaLaw.sphere (a : AreaLaw P) (h : ∀ x, 0 < P.U x) :
    SphereLaw ν P.rho (P.direction 0) (P.direction 1) := by
  have meas (i : Fin 2) : Measurable (P.direction i) := by
    have m := a.measurable
    unfold JetPair.direction JetPair.U
    exact (m i).div ((Complex.continuous_ofReal.comp Real.continuous_sqrt).measurable.comp
      (((m 0).norm.pow_const (2:ℕ)).add ((m 1).norm.pow_const (2:ℕ))))
  have one : (∫ x, P.rho x ∂ν) = 1 := by
    simpa using a.radial (fun _ => 1) continuous_const
  exact ⟨P.lift_unit h,meas 0,meas 1,Integrable.of_integral_ne_zero (by rw [one]; norm_num),
    a.radial,a.rotate⟩

#print axioms Expansion.caps
#print axioms AreaLaw.sphere
end
end Bolza.Crossing
