import NineteenRealization
import EighteenMeanODE

/-! # Centered disk equations

The Laplacian convention can be read on a single Poincaré disk. At a
point z use the coordinate 2(w-z)/(1-conj(z)w), up to a unit factor.
In this normal coordinate the positive Laplacian is the negative trace
of the ordinary Hessian at the origin. -/
namespace Bolza.Quasi.Surface
open Lens Metric Filter Topology Set Real MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

def DiskEquation (u v : ℂ → ℝ) : Prop :=
  ∀ z ∈ ball (0:ℂ) 1, ∃ (r : ℂ) (F : ℂ → ℝ), ‖r‖ = 1 ∧
    ContDiffAt ℝ 2 F 0 ∧ (chartJet F).l = v z ∧
    u =ᶠ[𝓝 z] fun w => F (2 * Tube.shift z r w)

theorem C2.on_disk {X : Type} [TopologicalSpace X] {p : X → ℂ → X}
    {f : X → ℝ} (c : Tube.Centered p) (hf : C2 p f) (x : X) :
    DiskEquation (f ∘ p x) (lap p f ∘ p x) := by
  intro z hz
  obtain ⟨r,hr,m⟩ := c.move x z hz
  refine ⟨r,chart p f (p x z),hr,hf _,rfl,?_⟩
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  change f (p x w) = f (p (p x z) (2 * Tube.shift z r w / 2))
  rw [mul_div_cancel_left₀ _ (by norm_num),Tube.shift,m w hw]

/-- The regular radial solution with a prescribed central value is unique.
Use the energy of the difference. Its derivative has the correct sign on
the open interval, and the energy is continuous at the singular endpoint. -/
theorem radial_zero {b v : ℝ → ℝ} {lam : ℝ} (hl : 0 < lam)
    (init : b 0 = 0) (zero : v 0 = 0)
    (db : ∀ s ∈ Icc (0:ℝ) 1, HasDerivAt b (v s) s)
    (dv : ∀ s ∈ Ioc (0:ℝ) 1, HasDerivAt v (-lam*b s - cosh s / sinh s * v s) s)
    (cv : ContinuousOn v (Icc 0 1)) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : b r = 0 := by
  let E (s : ℝ) := v s * v s + lam*(b s * b s)
  have cb : ContinuousOn b (Icc 0 1) :=
    fun s hs => (db s hs).continuousAt.continuousWithinAt
  have ce : ContinuousOn E (Icc 0 1) :=
    (cv.mul cv).add (continuousOn_const.mul (cb.mul cb))
  have dec (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : ∃ d, HasDerivAt E d x ∧ d ≤ 0 := by
    have u := db x ⟨hx.1.le,hx.2.le⟩
    have w := dv x ⟨hx.1,hx.2.le⟩
    refine ⟨_,(w.mul w).add ((u.mul u).const_mul lam),?_⟩
    have e := mul_nonneg (div_nonneg (cosh_pos x).le (sinh_pos_iff.mpr hx.1).le)
      (sq_nonneg (v x))
    linarith only [e]
  have m : AntitoneOn E (Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) ce
    · rw [interior_Icc]
      intro y hy
      obtain ⟨d,e,_⟩ := dec y hy
      exact e.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      obtain ⟨d,e,p⟩ := dec y hy
      rwa [e.deriv]
  have h := m (left_mem_Icc.mpr zero_le_one) hr hr.1
  simp only [E,init,zero,mul_zero,add_zero] at h
  have k : b r * b r ≤ 0 := by
    apply le_of_mul_le_mul_left _ hl
    linarith only [h,sq_nonneg (v r)]
  nlinarith only [k]

#print axioms C2.on_disk
#print axioms radial_zero
end
end Bolza.Quasi.Surface
