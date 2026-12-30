import GLPoint
/-! # Centered Rayleigh tests on the deformed surface -/
namespace Klein.Stability
open MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option maxRecDepth 13000

variable {S : Type*} [MeasurableSpace S] (μ : Measure S)

def base (f : S → ℝ) := ∫ x, (f x)^2 ∂μ

def moment {E : Type*} [NormedAddCommGroup E] (m : S → ℂ) (f : S → E) :=
  ∫ x, ‖m x‖^2 * ‖f x‖^2 ∂μ

def stress (m v : S → ℂ) := ∫ x, linear (m x) (v x) ∂μ

/-- The old eigenfunction has mean zero. The trial function on the
new surface is centered by a possibly different constant. The new
area relative to the old area is a(x)(1-|m(x)|²). -/
structure Row (g eig : ℝ) (m : S → ℂ) (a f : S → ℝ) (v : S → ℂ) : Prop where
  meanInt : Integrable f μ
  mean : (∫ x, f x ∂μ) = 0
  sq : Integrable (fun x => (f x)^2) μ
  dir : Integrable (fun x => ‖v x‖^2) μ
  eigen : (∫ x, ‖v x‖^2 ∂μ) = g * base μ f
  linearInt : Integrable (fun x => linear (m x) (v x)) μ
  energyInt : Integrable (fun x => energy (m x) (v x)) μ
  massInt : Integrable (fun x => ‖m x‖^2 * ‖f x‖^2) μ
  gradInt : Integrable (fun x => ‖m x‖^2 * ‖v x‖^2) μ
  test : ∃ c : ℝ, Integrable (fun x => a x * (1-‖m x‖^2)*(f x-c)^2) μ ∧
    eig * (∫ x, a x * (1-‖m x‖^2)*(f x-c)^2 ∂μ) ≤ ∫ x, energy (m x) (v x) ∂μ

variable {μ} {g eig : ℝ} {m : S → ℂ} {a f : S → ℝ} {v : S → ℂ}
    (r : Row μ g eig m a f v) {k : ℝ}

include r in
theorem Row.bound (hm : ∀ᵐ x ∂μ, ‖m x‖ ≤ k) (hk : k < 1)
    (ha : ∀ᵐ x ∂μ, 1 ≤ a x) {q : ℝ} (pos : 0 ≤ q) (hyp : q ≤ eig) :
    q * (base μ f - 1/(1-k^2) * moment μ m f) ≤
      g * base μ f + stress μ m v + 2/(1-k) * moment μ m v := by
  obtain ⟨c,ic,test⟩ := r.test
  let F := fun x => a x * (1-‖m x‖^2)*(f x-c)^2
  have cp (x : S) (h : ‖m x‖ ≤ k) : 0 ≤ 1-‖m x‖^2 := by
    nlinarith [norm_nonneg (m x)]
  have p : 0 ≤ ∫ x, F x ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hm,ha] with x h b
    exact mul_nonneg (mul_nonneg (by linarith) (cp x h)) (sq_nonneg _)
  have mass : base μ f - 1/(1-k^2) * moment μ m f ≤ ∫ x, F x ∂μ := by
    have j := r.massInt.const_mul (1/(1-k^2))
    have d := r.meanInt.const_mul (2*c)
    have b := integral_mono_ae ((r.sq.sub' j).sub' d) ic (by
      filter_upwards [hm,ha] with x h b
      have C := centered (m x) (f x) c k h hk
      simp only [Pi.sub_apply, Real.norm_eq_abs,sq_abs]
      refine C.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      exact le_mul_of_one_le_left (cp x h) b)
    rw [integral_sub (r.sq.sub' j) d,integral_sub r.sq j,integral_const_mul,integral_const_mul,
      r.mean,mul_zero,sub_zero] at b
    exact b
  refine (mul_le_mul_of_nonneg_left mass pos).trans ((mul_le_mul_of_nonneg_right hyp p).trans
    (test.trans ?_))
  have j := r.gradInt.const_mul (2/(1-k))
  have b := integral_mono_ae r.energyInt ((r.dir.add'' r.linearInt).add'' j)
    (hm.mono (fun x h => energy_upper _ _ k h hk))
  rw [integral_add (r.dir.add'' r.linearInt) j, integral_add r.dir r.linearInt,
    r.eigen,integral_const_mul] at b
  exact b

#print axioms Row.bound
end
end Klein.Stability
