import ThermalIdentity
import ThermalKernel

namespace Bolza.Thermal
open Set MeasureTheory Real Filter
noncomputable section
set_option maxHeartbeats 4000000

/-- The contribution of the identity in the periodized heat kernel, in
the Plancherel normalization for a surface of area 4π. -/
def diagonal : ℝ :=
  exp (-0.0875) * ∫ x in Ioi (0:ℝ), 2*x * exp (-(0.35*x^2)) * tanh (π*x)

private theorem ratio (x : ℝ) :
    tanh x = 1 - 2 * (exp (-(2*x))/(1+exp (-(2*x)))) := by
  rw [tanh_eq_sinh_div_cosh,sinh_eq,cosh_eq,show -(2*x) = -x + -x by ring,
    exp_add,exp_neg]
  field_simp
  ring

theorem diagonal_eq : diagonal =
    exp (-0.0875) * (1/0.35 - 4 * ∫ x in Ioi (0:ℝ), defect x) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p:=2) (q:=1) (b:=0.35)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [rpow_one,show (2:ℝ) = ↑(2:ℕ) by norm_num,rpow_natCast] at h
  rw [show (-((1:ℝ)+1) / ↑(2:ℕ)) = -1 by norm_num, rpow_neg_one,
      show ((1:ℝ)+1) / ↑(2:ℕ) = 1 by norm_num,Gamma_one] at h
  have eq : (fun x : ℝ => 2*x * exp (-(0.35*x^2)) * tanh (π*x)) =
      fun x : ℝ => 2 * (x * exp (-0.35*x^2)) - 4 * defect x := by
    funext x
    unfold defect
    rw [ratio,← mul_assoc 2 π x, neg_mul]
    ring
  unfold diagonal
  rw [eq,integral_sub (((integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<0.35)).integrableOn).const_mul 2)
       (defectFinite.const_mul 4), integral_const_mul,integral_const_mul,h]
  norm_num

def tail (f : ℝ → ℝ) (y : ℝ) := f y * sinh (4.5855+y)

def radial (f : ℝ → ℝ) := f 0 * (cosh 4.5855 - cosh 1.5285) +
    ∫ y in Ioi (0:ℝ), tail f y

def excess {X : Type} [PseudoMetricSpace X] (base x : X) := max 0 (dist base x - 4.5855)

/-- A deck orbit indexed by nonidentity elements. The intended X is the
hyperbolic plane and μ is hyperbolic area divided by 2π, restricted to the
complement of the open ball of radius i about the basepoint. The two
integration inputs are the disk area formula and polar coordinates. -/
structure Orbit {X : Type} [PseudoMetricSpace X] [MeasurableSpace X] (μ : Measure X) where
  base : X
  centers : ℕ → X
  displacement : ∀ j, 1 + √2 ≤ cosh (dist base (centers j) / 2)
  spacing : ∀ i j, i ≠ j → 1 + √2 ≤ cosh (dist (centers i) (centers j) / 2)
  measurable : ∀ j, MeasurableSet (Metric.ball (centers j) 1.5285)
  area : ∀ j, μ.real (Metric.ball (centers j) 1.5285) = cosh 1.5285 - 1
  polar : ∀ f : ℝ → ℝ, Continuous f → (∀ y, 0 ≤ y → 0 ≤ f y) →
    IntegrableOn (tail f) (Ioi (0:ℝ)) →
    Integrable (fun x => f (excess base x)) μ ∧ (∫ x, f (excess base x) ∂μ) = radial f

section
variable {X : Type} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} (o : Orbit μ)

abbrev Orbit.distance (j : ℕ) := dist o.base (o.centers j)
abbrev Orbit.ball (j : ℕ) := Metric.ball (o.centers j) 1.5285

theorem Orbit.finite (j : ℕ) : μ (o.ball j) ≠ ⊤ := by
  intro h
  have e : μ.real (o.ball j) = 0 := by simp [Measure.real,h]
  rw [show μ.real (o.ball j) = cosh 1.5285 - 1 from o.area j] at e
  linarith only [e,coshI.1]

omit [MeasurableSpace X] in
/-- The precise half-systole is specified by its hyperbolic cosine. -/
theorem diameter {u v : X} (h : 1 + √2 ≤ cosh (dist u v / 2)) : 3.057 ≤ dist u v := by
  have e := cosh_le_cosh.mp (coshI.2.trans h)
  rw [abs_of_pos (by norm_num : (0:ℝ)<1.5285),
    abs_of_nonneg (div_nonneg dist_nonneg (by norm_num))] at e
  linarith only [e]

theorem Orbit.disjoint (i j : ℕ) (ne : i ≠ j) : Disjoint (o.ball i) (o.ball j) :=
  Metric.ball_disjoint_ball (by linarith only [diameter (o.spacing i j ne)])

theorem Orbit.separation (j : ℕ) (x : X) (hx : x ∈ o.ball j) :
    3.057 + excess o.base x ≤ o.distance j := by
  rw [excess,add_comm,← le_sub_iff_add_le,max_le_iff]
  have d : dist (o.centers j) x < 1.5285 := by
    rw [dist_comm]; exact hx
  unfold distance
  constructor
  · linarith only [diameter (o.displacement j)]
  · linarith only [dist_triangle o.base (o.centers j) x,d]

theorem Orbit.pack (s : Finset ℕ)
    {f : ℝ → ℝ} (cf : Continuous f) (nf : ∀ y, 0 ≤ y → 0 ≤ f y)
    (bound : ∀ y d, 0 ≤ y → 3.057+y ≤ d → kernel d ≤ f y)
    (it : IntegrableOn (tail f) (Ioi (0:ℝ))) :
    4*π * (∑ j ∈ s, kernel (o.distance j)) ≤ 4*π / (cosh 1.5285 - 1) * radial f := by
  obtain ⟨fi,ri⟩ := o.polar f cf nf it
  have b : (∑ j ∈ s, kernel (o.distance j)) * (cosh 1.5285 - 1) ≤ radial f := by
    rw [Finset.sum_mul,← ri]
    refine le_trans ?_ (setIntegral_le_integral (s := ⋃ j ∈ s, o.ball j) fi
      (Eventually.of_forall (fun x => nf _ (le_max_left 0 (dist o.base x - 4.5855)))))
    rw [integral_finset_biUnion _ (fun j _ => o.measurable j)
      (fun i _ j _ hij => o.disjoint i j hij) (fun _ _ => fi.integrableOn)]
    apply Finset.sum_le_sum
    intro j _
    rw [← o.area j]
    exact setIntegral_ge_of_const_le (o.measurable j) (o.finite j)
      (fun x hx => bound _ _ (le_max_left 0 (dist o.base x - 4.5855)) (o.separation j x hx)) fi.integrableOn
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith only [coshI.1]),mul_assoc]
  exact mul_le_mul_of_nonneg_left b (by positivity)

end

/-- The periodized heat trace in spatial-average normalization. The
constant mode contributes one. At each basepoint the nonidentity part
is the sum over its deck orbit. In the geometric application ν is the
probability measure obtained by dividing surface area by 4π. -/
def Periodized (lam : ℕ → ℝ) : Prop :=
    ∃ (B : Type) (m : MeasurableSpace B), letI := m
    ∃ (ν : Measure B) (orb : B → ℝ),
      IsProbabilityMeasure ν ∧ Integrable orb ν ∧
      HasSum (fun i => heat (lam i)) (diagonal + (∫ b, orb b ∂ν) - 1) ∧
      ∀ b, ∃ (X : Type) (q : PseudoMetricSpace X) (mX : MeasurableSpace X), letI := q
      letI := mX
      ∃ (μ : Measure X) (o : Orbit μ),
        HasSum (fun j => 4*π * kernel (o.distance j)) (orb b)

theorem traceBound {lam : ℕ → ℝ} (p : Periodized lam)
    {f : ℝ → ℝ} (cf : Continuous f) (nf : ∀ y, 0 ≤ y → 0 ≤ f y)
    (bound : ∀ y d, 0 ≤ y → 3.057+y ≤ d → kernel d ≤ f y)
    (it : IntegrableOn (tail f) (Ioi (0:ℝ))) (s : Finset ℕ) :
    1 + ∑ i ∈ s, heat (lam i) ≤ diagonal + 4*π / (cosh 1.5285 - 1) * radial f := by
  obtain ⟨B,m,ν,orb,pr,integral,series,orbits⟩ := p
  letI : IsProbabilityMeasure ν := pr
  have b : ∀ x, orb x ≤ 4*π / (cosh 1.5285 - 1) * radial f := by
    intro x
    obtain ⟨X,q,mX,μ,o,h⟩ := orbits x
    apply hasSum_le_of_sum_le h
    intro t
    rw [← Finset.mul_sum]
    exact o.pack t cf nf bound it
  have e := integral_mono integral (integrable_const _) b
  rw [integral_const,measureReal_univ_eq_one,one_smul] at e
  have u := sum_le_hasSum s (fun i _ => show 0 ≤ heat (lam i) from (exp_pos _).le) series
  linarith only [e,u]

#print axioms diagonal_eq
#print axioms Orbit.pack
#print axioms traceBound
end
end Bolza.Thermal
