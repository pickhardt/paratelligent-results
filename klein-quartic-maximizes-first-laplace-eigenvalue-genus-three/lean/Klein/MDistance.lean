import MResults
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Stability for the infimum of half log dilatations

For the moduli-space interpretation, A x must consist of the Beltrami
coefficients of admissible maps from the reference surface to x. The
definition takes an infimum over the maps and all their almost-everywhere
bounds, so no attainment or uniqueness assertion is needed. -/
namespace Klein.SpectralSurface
open MeasureTheory Real
attribute [local instance] Base.normed Base.inner
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

variable {X S : Type} [MeasurableSpace S]
    {μ : Measure S} {A : X → Set (S → ℂ)} {x : X}

def cost (k : ℝ) := Real.log ((1+k)/(1-k))/2

def costs (μ : Measure S) (A : X → Set (S → ℂ)) (x : X) : Set ℝ :=
  {r | ∃ m ∈ A x, ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ (∀ᵐ z ∂μ, ‖m z‖ ≤ k) ∧ r = cost k}

def distance (μ : Measure S) (A : X → Set (S → ℂ)) (x : X) : ℝ :=
  sInf (costs μ A x)

theorem cost_nonneg {k : ℝ} (hk : 0 ≤ k) (hu : k < 1) : 0 ≤ cost k := by
  unfold cost
  refine div_nonneg (Real.log_nonneg ?_) (by norm_num)
  rw [le_div_iff₀ (by linarith)]
  linarith

theorem distance_le {m : S → ℂ} {k : ℝ} (hm : m ∈ A x) (hk : 0 ≤ k) (hu : k < 1)
    (h : ∀ᵐ z ∂μ, ‖m z‖ ≤ k) : distance μ A x ≤ cost k := by
  apply csInf_le _ (show cost k ∈ costs μ A x from ⟨m,hm,k,hk,hu,h,rfl⟩)
  refine ⟨0,?_⟩
  rintro r ⟨_,_,_,p,q,_,rfl⟩
  exact cost_nonneg p q

theorem cost_small {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 0.00000000182) :
    cost (0.51*t) ≤ 0.510001*t := by
  have q : 0 < 1-0.51*t := by linarith
  have v : 0 < 1+0.51*t := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos v q)
  have z : (1+0.51*t)/(1-0.51*t) ≤ 1 + 2*(0.510001*t) := by
    rw [div_le_iff₀ q]
    linarith only [ht,mul_le_mul_of_nonneg_left hu ht]
  unfold cost
  linarith

variable {M E B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace S] [CompactSpace S] [T2Space S] [BorelSpace S]
    [FiniteDimensional ℝ E] [MeasurableSpace B] {ν : Measure B}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {eig : X → ℝ} {K : X} {model : E → X}

structure Realization (a : Inputs M μ ν eig K model) (A : X → Set (S → ℂ)) : Prop where
  available : ∀ x, (costs μ A x).Nonempty
  identity : (0 : S → ℂ) ∈ A K
  admissible : ∀ h (ht : 0 < ‖h‖) (hu : ‖h‖ ≤ 0.065),
    (a.trials h ht hu).frame.m ∈ A (model h)

namespace Realization
variable {a : Inputs M μ ν eig K model} (r : Realization a A)
include r

omit [T2Space S] in
theorem nonnegative (x : X) : 0 ≤ distance μ A x := by
  refine le_csInf (r.available x) ?_
  rintro y ⟨_,_,_,p,q,_,rfl⟩
  exact cost_nonneg p q

omit [T2Space S] in
theorem origin : distance μ A K = 0 := by
  have z := distance_le (μ:=μ) r.identity (le_refl 0) (by norm_num) (by simp)
  exact le_antisymm (by simpa [cost] using z) (r.nonnegative K)

theorem radius {h : E} (hu : ‖h‖ < 0.00000000182) :
    distance μ A (model h) ≤ 0.510001*‖h‖ := by
  by_cases z : h = 0
  · simp [z,a.origin,r.origin]
  have hh : ‖h‖ ≤ 0.065 := by linarith
  let d := a.trials h (norm_pos_iff.mpr z) hh
  have hm := r.admissible h (norm_pos_iff.mpr z) hh
  exact (distance_le hm (by positivity) (by linarith) (d.frame.weight (norm_nonneg _)).bounded).trans
    (cost_small (norm_nonneg _) hu.le)

theorem high (hx : G ≤ eig x) :
    distance μ A x < 0.000000000929 ∧ 0.05162*distance μ A x ≤ eig K - eig x := by
  obtain ⟨h,rfl,hu,_,_,drop⟩ := stability a hx
  constructor <;> linarith only [r.radius hu,drop,hu,norm_nonneg h]

theorem gap (x : X) :
    min 0.00000000004785 (0.05162*distance μ A x) ≤ eig K - eig x := by
  rcases lt_or_ge (eig x) G with low|hi
  · apply min_le_of_left_le
    unfold G at low
    linarith only [low,a.center.tight.1]
  exact min_le_of_right_le (r.high hi).2

#print axioms gap
end Realization
end
end Klein.SpectralSurface

