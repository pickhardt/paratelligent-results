import NCHolomorphic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions

/-! Taylor coefficients at zero by repeated removal of the constant term. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset ComplexTest Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 28000

namespace Jets
abbrev F := ℂ → ℂ
abbrev Hol (f : F) := AnalyticAt ℂ f 0
variable {f g : F}

theorem step (h : Hol f) : Hol (dslope f 0) := by
  obtain ⟨_,p⟩ := h
  exact ⟨_,p.has_fpower_series_dslope_fslope⟩

theorem split (f : F) (z : ℂ) : f z = f 0 + z * dslope f 0 z := by
  have e := sub_smul_dslope f 0 z
  rw [sub_zero,smul_eq_mul] at e
  rw [e,add_sub_cancel]

theorem shift (h : Hol f) : dslope (fun z => z * f z) 0 = f := by
  funext z
  by_cases t : z = 0
  · subst z
    rw [dslope_same]
    simpa using ((hasDerivAt_id' (0:ℂ)).mul h.differentiableAt.hasDerivAt).deriv
  · simpa using dslope_sub_smul_of_ne f t

theorem step_add (a : Hol f) (b : Hol g) :
    dslope (f + g) 0 = dslope f 0 + dslope g 0 := by
  funext z
  by_cases t : z = 0
  · subst z
    rw [Pi.add_apply,dslope_same,dslope_same,dslope_same]
    exact (a.differentiableAt.hasDerivAt.add b.differentiableAt.hasDerivAt).deriv
  · simp [dslope_of_ne _ t,slope]
    ring

theorem step_smul (a : Hol f) (k : ℝ) :
    dslope (k • f) 0 = k • dslope f 0 := by
  funext z
  by_cases t : z = 0
  · subst z
    rw [Pi.smul_apply,dslope_same,dslope_same]
    exact (a.differentiableAt.hasDerivAt.const_smul k).deriv
  · simp [dslope_of_ne _ t,slope,Complex.real_smul]
    ring

def coeff : ℕ → F → ℂ
  | 0, f => f 0
  | n+1, f => coeff n (dslope f 0)

theorem add (n : ℕ) (a : Hol f) (b : Hol g) :
    coeff n (f+g) = coeff n f + coeff n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [coeff,step_add a b,ih (step a) (step b),coeff,coeff]

theorem smul (n : ℕ) (a : Hol f) (k : ℝ) :
    coeff n (k • f) = k • coeff n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [coeff,step_smul a,ih (step a),coeff]

theorem divide (n : ℕ) (a : Hol f) (h : ∀ i < n, coeff i f = 0) :
    ∃ g, Hol g ∧ ∀ z, f z = z^n * g z := by
  induction n generalizing f with
  | zero => exact ⟨f,a,fun z => by simp⟩
  | succ n ih =>
    obtain ⟨g,b,e⟩ := ih (step a) (fun i hi => h (i+1) (Nat.succ_lt_succ hi))
    refine ⟨g,b,fun z => ?_⟩
    rw [split f z,show f 0 = 0 from h 0 (Nat.zero_lt_succ _),e]
    ring

theorem vanishing (n : ℕ) (a : Hol f) :
    coeff n (fun z => z^(n+1) * f z) = 0 := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [coeff,show (fun z => z^(n+1+1) * f z) =
      (fun z => z*(z^(n+1)*f z)) by funext z;ring]
    have m : Hol (fun z => z^(n+1) * f z) := (analyticAt_id.fun_pow (n+1)).fun_mul a
    rw [shift m]
    exact ih

end Jets
#print axioms Jets.divide
#print axioms Jets.vanishing
end
end Klein.Stability.Tiles.Triangulation
