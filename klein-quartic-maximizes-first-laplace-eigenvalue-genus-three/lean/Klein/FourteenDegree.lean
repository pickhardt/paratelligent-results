import FourteenDegreeNormalize
import FourteenDegreeRegular

/-! Construct the three degree fields of the Klein chart from the
ordinary Brouwer degree theorem. The uniqueness hypothesis needed
here concerns the center fiber only. No differentiability at a
preimage of the endpoint is assumed. -/
namespace Klein.HarmonicBall
open Metric Set
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {H M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : H → M} {radius : H → ℝ} {origin : H}
    {path : ℝ → M} {coord : M → Fin 12 → ℝ}
    (a : HarmonicBall f radius origin path coord E) (D : BrouwerDegree E)

private theorem compact_domain : IsCompact (closure (ball (0 : E) 0.14)) := by
  letI := FiniteDimensional.proper ℝ E
  exact (isCompact_closedBall (0 : E) 0.14).of_isClosed_subset isClosed_closure
    closure_ball_subset_closedBall

def degree (p : M) : ℤ := D.value a.normalized (ball (0 : E) 0.14) (a.target p)

theorem center_index (h : ∀ x, f x = f origin → x = origin) :
    a.degree D (f origin) = 1 := by
  unfold degree
  rw [← a.at_zero]
  apply D.unit_index isOpen_ball compact_domain a.continuous
    (by simp; norm_num) _ a.derivative
  intro z hz e
  rw [a.at_zero] at e
  obtain ⟨x,hx,he⟩ := a.decode hz e
  exact hx.symm.trans ((congrArg (fun u => (a.encode u).val) (h x he)).trans a.center)

theorem constancy (b : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ h, radius h = 0.14 → f h ≠ path s) :
    a.degree D (path 0) = a.degree D (path 1) :=
  D.along isOpen_ball compact_domain a.continuous a.segment (a.avoids b)

theorem preimage (p : M) (d : a.degree D p ≠ 0) : ∃ h, f h = p := by
  have t : a.target p ∈ a.normalized '' closure (ball (0 : E) 0.14) := by
    by_contra b
    exact d (D.zero_of_missing isOpen_ball compact_domain a.continuous b)
  obtain ⟨z,hz,e⟩ := t
  obtain ⟨x,_,r⟩ := a.decode hz e
  exact ⟨x,r⟩

def toDegree : DegreeData f radius origin path where
  degree := a.degree D
  index h := by rw [a.center_index D h]; exact one_ne_zero
  invariant := a.constancy D
  existence := a.preimage D

include a D in
theorem interior_endpoint (h : ∀ x, f x = f origin → x = origin)
    (s : path 0 = f origin)
    (b : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x, radius x = 0.14 → f x ≠ path t) :
    ∃ x, radius x < 0.14 ∧ f x = path 1 := by
  have d : a.degree D (path 1) ≠ 0 := by
    rw [← a.constancy D b,s,a.center_index D h]
    exact one_ne_zero
  obtain ⟨x,r⟩ := a.preimage D _ d
  have hi : radius x ≤ 0.14 := by
    rw [← a.norm_eq]
    simpa only [mem_closedBall,dist_zero_right] using (a.encode x).property
  exact ⟨x,hi.lt_of_ne (fun e => b 1 zero_le_one le_rfl x e r),r⟩

#print axioms center_index
#print axioms constancy
#print axioms preimage
#print axioms toDegree
#print axioms interior_endpoint
end
end Klein.HarmonicBall
