import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Klein
set_option maxHeartbeats 1600000

/-- Derivatives of the path in log-trace coordinates. Only their
geometric construction and the upper curvature estimate are external. -/
def Curvature (f : ℝ → ℝ) : Prop :=
  ∃ g h : ℝ → ℝ, ∀ x ∈ Set.Icc (0:ℝ) 1,
    HasDerivAt f (g x) x ∧ HasDerivAt g (h x) x ∧ h x ≤ 0.017

theorem interpolate {f : ℝ → ℝ} (hf : Curvature f) {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) :
    (1-s)*f 0 + s*f 1 - 0.017*s*(1-s)/2 ≤ f s := by
  obtain ⟨g,h,d⟩ := hf
  let I := Set.Icc (0:ℝ) 1
  let u := fun x : ℝ => f x - 0.0085*(x*x)
  let v := fun x : ℝ => g x - 0.017*x
  have a (x : ℝ) (hx : x ∈ I) : HasDerivAt u (v x) x := by
    have b := hasDerivAt_id' x
    have c := (d x hx).1.sub ((b.mul b).const_mul (0.0085:ℝ))
    dsimp only [v,u]
    convert c using 1; ring
  have b (x : ℝ) (hx : x ∈ I) : HasDerivAt v (h x - 0.017) x := by
    simpa only [mul_one] using (d x hx).2.1.sub ((hasDerivAt_id' x).const_mul (0.017:ℝ))
  have conc : ConcaveOn ℝ I u :=
    concaveOn_of_hasDerivWithinAt2_nonpos (f' := v) (f'' := fun x => h x - 0.017)
      (convex_Icc _ _) (fun x hx => (a x hx).continuousAt.continuousWithinAt)
      (fun x hx => (a x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => (b x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => sub_nonpos.mpr (d x (interior_subset hx)).2.2)
  have q := conc.2 (show (0:ℝ) ∈ I from ⟨le_rfl,zero_le_one⟩)
    (show (1:ℝ) ∈ I from ⟨zero_le_one,le_rfl⟩) (sub_nonneg.mpr hu) hs (sub_add_cancel 1 s)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, u] at q
  linarith only [q]

#print axioms interpolate
end Klein
