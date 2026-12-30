import EighteenVariation

/-! # A metric from the projected Beltrami triple

The pointwise estimate for the Beltrami differential follows from
the certified radial density of the unprojected triple, component
errors and Cauchy–Schwarz, with the original normalization of §6. -/
namespace Bolza.Deformation
open Real MeasureTheory
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
variable {X : Type} [MeasurableSpace X] {μ ν : Measure X}
    {t lam : ℝ} {c : TrialCoefficients lam}

def combine (v w : First.V) (b : Fin 3 → ℂ) :=
  ∑ i, ((w i : ℂ) - (v i : ℂ)*Complex.I) * b i

theorem combined {v w : First.V} (b : Fin 3 → ℂ) (ht : 0 ≤ t)
    (size : t^2 = First.sq v + First.sq w)
    (bound : avg (fun i => ‖b i‖^2) ≤ 0.095192) :
    ‖combine v w b‖ ≤ 0.535*t := by
  let a (i : Fin 3) := (w i : ℂ) - (v i : ℂ)*Complex.I
  have k : ‖combine v w b‖ ≤ ∑ i, ‖a i‖ * ‖b i‖ := by
    simp only [← norm_mul]
    exact norm_sum_le _ _
  have eq (i : Fin 3) : ‖a i‖^2 = w i^2 + v i^2 := by
    simp [a,Complex.sq_norm,Complex.normSq_apply]
    ring
  have tot : (∑ i, ‖a i‖^2) = t^2 := by
    simp only [eq,Fin.sum_univ_succ,Finset.sum_empty,add_zero]
    rw [size,First.sq,First.sq]
    norm_num
    ring
  have cap : (∑ i, ‖b i‖^2) ≤ 0.535^2 := by
    simp only [Fin.sum_univ_succ,Finset.sum_empty,add_zero]
    unfold avg at bound
    norm_num at bound ⊢
    linarith only [bound]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun i => ‖b i‖)
  rw [tot] at cs
  apply le_of_sq_le_sq _ (by positivity)
  exact (pow_le_pow_left₀ (norm_nonneg _) k 2).trans (cs.trans (by
    rw [mul_pow,mul_comm (0.535^2:ℝ)]
    exact mul_le_mul_of_nonneg_left cap (sq_nonneg t)))

structure Marking (μ ν : Measure X) (t : ℝ) (c : TrialCoefficients lam) where
  v : First.V
  w : First.V
  size : t^2 = First.sq v + First.sq w
  b : X → Fin 3 → ℂ
  sample : ∀ x, Nonempty (MassField.PointSample c.raw.q c.loss.m (avg fun i => ‖b x i‖^2))
  total : μ.real Set.univ = 4*π
  u : X → ℝ
  op : X → ℝ
  curvature : ∀ x, op x + jac (combine v w (b x)) (u x) = 1
  min : ∃ a, (∀ x, u a ≤ u x) ∧ op a ≤ 0
  max : ∃ a, (∀ x, u x ≤ u a) ∧ 0 ≤ op a
  meas : Measurable (fun x => jac (combine v w (b x)) (u x))
  area : μ.withDensity (fun x => ENNReal.ofReal (jac (combine v w (b x)) (u x))) =
    ENNReal.ofReal (4*π) • ν

theorem Marking.cap (a : Marking μ ν t c) (x : X) :
    avg (fun i => ‖a.b x i‖^2) ≤ 0.095192 := by
    obtain ⟨s⟩ := a.sample x
    have h := (Radial.bounds s.point s.inside c.raw.beltrami.1 c.raw.beltrami.2).2
    have l := (c.loss.bounds c.raw.norms.2.2.1).2.2.2
    linarith only [h,(abs_le.mp s.error).2,l]

theorem Marking.pair (a : Marking μ ν t c) (ht : 0 < t)
    (small : Real.sqrt (First.sq a.v) < 3.2*t^2) (x : X) (k : ℂ)
    (parity : (t:ℂ)*k = 2*combine a.v 0 (a.b x)) :
    ‖k‖ ≤ 3.424*t := by
  have sz : Real.sqrt (First.sq a.v)^2 = First.sq a.v + First.sq 0 := by
    rw [Real.sq_sqrt (show 0 ≤ First.sq a.v by unfold First.sq; positivity)]
    simp [First.sq]
  have b := combined (a.b x) (Real.sqrt_nonneg _) sz (a.cap x)
  have q := congrArg norm parity
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,norm_mul,
    show ‖(2:ℂ)‖ = 2 by norm_num] at q
  apply le_of_mul_le_mul_left _ ht
  linarith only [q,b,small]

def Marking.metric (a : Marking μ ν t c) (ht : 0 < t) : Metric μ ν t where
  total := a.total
  bel := fun x => combine a.v a.w (a.b x)
  u := a.u
  op := a.op
  small := by
    intro x
    apply combined _ ht.le a.size
    exact a.cap x
  curvature := a.curvature
  min := a.min
  max := a.max
  meas := a.meas
  area := a.area

variable [TopologicalSpace X] [CompactSpace X] [BorelSpace X]
structure Fields (ν : Measure X) (p : X → ℂ → X) (t : ℝ) (c : TrialCoefficients lam)
    (D : First.Compression c.c₁) (ht : 0 < t) where
  μ : Measure X
  [finite : IsFiniteMeasure μ]
  chart : Marking μ ν t c
  large : 3.2*t^2 ≤ Real.sqrt (First.sq chart.v) →
    ∀ u : First.V, First.sq u = 1 → Nonempty (Mode (chart.metric ht) p lam (D.eval chart.v chart.w u))
  small : Real.sqrt (First.sq chart.v) < 3.2*t^2 →
    ∃ f : Corrected (chart.metric ht) p c (Real.sqrt (First.sq chart.v)) (Real.sqrt (First.sq chart.w)),
      (∀ x, (t:ℂ)*(f.energy.m x + f.energy.n x) = 2*combine chart.v 0 (chart.b x)) ∧
      (∀ x, f.mass.F x = avg (fun i => ‖chart.b x i‖^2)) ∧
      (t*f.modes.i = chart.w 0 ∧ t*f.modes.j = chart.w 1 ∧ t*f.modes.k = chart.w 2)

private theorem length_eq {w i j k : ℝ} {u : First.V} (pos : 0 < t)
    (nw : 0 ≤ w) (size : w^2 = i^2 + j^2 + k^2) (hi : t*i = u 0) (hj : t*j = u 1)
    (hk : t*k = u 2) : Real.sqrt (First.sq u) = w*t := by
  have e : First.sq u = (w*t)^2 := by
    unfold First.sq
    rw [← hi,← hj,← hk,mul_pow w,size]
    ring
  rw [e,Real.sqrt_sq (mul_nonneg nw pos.le)]

def Fields.directions {p : X → ℂ → X} {D : First.Compression c.c₁} {ht : 0 < t}
    (a : Fields ν p t c D ht) : Directions ν p t c D :=
  letI := a.finite
  ⟨a.μ,a.chart.metric ht,a.chart.v,a.chart.w,a.chart.size,a.large,by
    intro h
    obtain ⟨f,e,u,hi,hj,hk⟩ := a.small h
    refine ⟨f,?_,?_,fun x => a.chart.pair ht h x _ (e x)⟩
    · intro x
      rw [u x]
      exact a.chart.sample x
    · exact length_eq ht f.nonneg f.modes.coordinates hi hj hk⟩

#print axioms combined
#print axioms Marking.metric
#print axioms Fields.directions
end
end Bolza.Deformation
