import HSNeumann
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof

namespace Klein.Sys.Shooting
open Real Set Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

/-! Prüfer phase with a globally bounded vector field. -/
theorem radius : 0 < R ∧ R < 2 := by norm_num [R]

def tau (t : ℝ) := sinh t / cosh t

theorem cont_tau : Continuous tau :=
  continuous_sinh.div continuous_cosh fun t => (cosh_pos t).ne'

theorem bound_tau (t : ℝ) : |tau t| ≤ 1 := by
  rw [tau,abs_div,abs_of_pos (cosh_pos _),div_le_iff₀ (cosh_pos _),one_mul]
  exact abs_le.mpr ⟨by linarith [exp_pos t,cosh_add_sinh t],(sinh_lt_cosh _).le⟩

def speed (k t x : ℝ) := k - tau t * (sin (2*x) / 2)

theorem bound_speed (k t x : ℝ) : k - 1/2 ≤ speed k t x ∧ speed k t x ≤ k + 1/2 := by
  have h : |tau t * (sin (2*x) / 2)| ≤ 1 / 2 := by
    rw [abs_mul,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    simpa using mul_le_mul (bound_tau t) (div_le_div_of_nonneg_right
      (abs_sin_le_one (2*x)) (show (0:ℝ) ≤ 2 by norm_num)) (by positivity) (by norm_num)
  unfold speed
  constructor <;> linarith [abs_le.mp h]

theorem lip (k t : ℝ) : LipschitzWith 1 (speed k t) := by
  have d (x : ℝ) : HasDerivAt (speed k t) (-(tau t * cos (2*x))) x := by
    convert ((((hasDerivAt_id' x).const_mul 2).sin.div_const 2).const_mul (tau t)).const_sub k using 1
    ring
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (d x).differentiableAt)
  intro x
  rw [(d x).deriv]
  exact_mod_cast (show ‖-(tau t * cos (2*x))‖ ≤ (1:ℝ) by
    rw [norm_neg,Real.norm_eq_abs,abs_mul]
    simpa using mul_le_mul (bound_tau t) (abs_cos_le_one (2*x)) (abs_nonneg _) zero_le_one)

structure Phase (k : ℝ) where
  f : ℝ → ℝ
  cont : Continuous f
  start : f 0 = 0
  ode : ∀ t ∈ Icc (0:ℝ) R, HasDerivAt f (speed k t (f t)) t

theorem solve (k : ℝ) (h : k ∈ Icc (1:ℝ) 3) : Nonempty (Phase k) := by
  have pl : IsPicardLindelof (speed k) (-1) 0 2 0 1 8 4 := by
    refine ⟨by norm_num,by norm_num,fun t _ => (lip _ t).lipschitzOnWith,
      fun x _ => (continuous_const.sub (cont_tau.mul continuous_const)).continuousOn,?_,by norm_num⟩
    intro t _ x _
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [bound_speed k t x,h.1,h.2]
  obtain ⟨f,hf,d⟩ := pl.exists_forall_hasDerivWithinAt_Icc_eq 0
  let clip := fun x : ℝ => min 2 (max (-1) x)
  have c : ContinuousOn f (Icc (-1:ℝ) 2) := fun x hx => (d x hx).continuousWithinAt
  refine ⟨⟨f ∘ clip,c.comp_continuous (by unfold clip;fun_prop)
    (by intro x; unfold clip; constructor <;> norm_num),?_,?_⟩⟩
  · simpa [clip] using hf
  intro t ht
  have n : Icc (-1:ℝ) 2 ∈ 𝓝 t := Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2,radius])
  have e : f ∘ clip =ᶠ[𝓝 t] f := by
    filter_upwards [n] with u hu
    simp only [Function.comp_apply,clip,max_eq_right hu.1,min_eq_right hu.2]
  rw [e.eq_of_nhds]
  exact ((d t (mem_of_mem_nhds n)).hasDerivAt n).congr_of_eventuallyEq e

#print axioms solve

end
end Klein.Sys.Shooting

