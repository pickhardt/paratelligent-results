import KRiccatiRow

/-! # Isothermal coordinates by a pair of ordinary differential equations

Two independent rows have the same scalar defect, which cancels in
their quotient. The initial conditions give a map centered at zero
whose differential there is z ↦ z + B(0) conj(z). Thus no separate
local solvability assertion about the Beltrami equation is required.
-/
namespace Bolza.Quasi.Surface.Curv
open Poincare Complex Filter Topology Riccati
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 17000

variable {N T B H : ℂ → ℂ} {z : ℂ}

private theorem quotient (n : DifferentiableAt ℝ N z) (t : DifferentiableAt ℝ T z)
    (nz : T z ≠ 0) (k : ℂ) :
    D k N z = T z * D k (fun w => N w / T w) z + (N z / T z) * D k T z := by
  have e : N =ᶠ[𝓝 z] fun w => T w * (N w / T w) := by
    filter_upwards [t.continuousAt.eventually_ne nz] with w hw
    exact (mul_div_cancel₀ _ hw).symm
  have p : DifferentiableAt ℝ (fun w => N w / T w) z := by
    simp only [div_eq_mul_inv]
    exact n.mul (t.inv nz)
  rw [Crossing.DiskOps.D_at _ e,D_mul k t p]

private theorem quotient_bel {b γ : ℂ}
    (n : DifferentiableAt ℝ N z) (t : DifferentiableAt ℝ T z) (nz : T z ≠ 0)
    (a : D I N z = D (-I) N z * b + γ * N z)
    (c : D I T z = D (-I) T z * b + γ * T z) :
    D I (fun w => N w / T w) z = D (-I) (fun w => N w / T w) z * b := by
  rw [quotient n t nz I,quotient n t nz (-I),c] at a
  apply mul_left_cancel₀ nz
  linear_combination a - γ * (div_mul_cancel₀ (N z) nz)

private theorem analytic_sol {u v : ℂ → ℂ}
    (a : ∀ᶠ z in 𝓝 (0:ℂ), HasDerivAt u (v z) z ∧ HasDerivAt v (H z * u z) z) :
    AnalyticAt ℂ u 0 ∧ AnalyticAt ℂ v 0 := by
  have j {f : ℂ → ℂ} (h : ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℂ f z) : AnalyticAt ℂ f 0 :=
    Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (h.filter_mono nhdsWithin_le_nhds) h.self_of_nhds.continuousAt
  exact ⟨j (a.mono fun _ h => h.1.differentiableAt),j (a.mono fun _ h => h.2.differentiableAt)⟩

private theorem iso_inj {f : ℂ → ℂ} {b : ℂ} (hb : ‖b‖ < 1)
    (p : D (-I) f 0 = 1) (q : D I f 0 = D (-I) f 0 * b) :
    Function.Injective (fderiv ℝ f 0) := by
  intro x y e
  apply sub_eq_zero.mp
  by_contra ne
  have val : fderiv ℝ f 0 (x-y) = 0 := by rw [map_sub,e,sub_self]
  rw [split_fderiv,q,p,one_mul,one_mul] at val
  have l := congrArg norm (eq_neg_of_add_eq_zero_left val)
  rw [norm_neg,norm_mul,norm_conj] at l
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr ne) hb).ne l.symm

theorem coordinate
    (ode : ∀ {q : ℂ → ℂ}, AnalyticAt ℂ q 0 → ∀ a b : ℂ, ∃ u v : ℂ → ℂ,
      u 0 = a ∧ v 0 = b ∧ ∀ᶠ t in 𝓝 (0:ℂ), HasDerivAt u (v t) t ∧ HasDerivAt v (q t * u t) t)
    (hol : AnalyticAt ℂ H 0) (small : ‖B 0‖ < 1)
    (eq : B =ᶠ[𝓝 (0:ℂ)] fun z => (1-‖z‖^2)^2 • star (H z)) :
    ∃ Φ : ℂ → ℂ, Φ 0 = 0 ∧ ContDiffAt ℝ 2 Φ 0 ∧
      Function.Injective (fderiv ℝ Φ 0) ∧ D I Φ =ᶠ[𝓝 0] fun z => D (-I) Φ z * B z := by
  obtain ⟨u,v,u₀,v₀,j⟩ := ode hol 1 0
  obtain ⟨s,t,s₀,t₀,k⟩ := ode hol 0 1
  let n := row u v
  let d := row s t
  have h : ContDiffAt ℝ 2 n 0 := row_smooth (analytic_sol j).1 (analytic_sol j).2
  have g : ContDiffAt ℝ 2 d 0 := row_smooth (analytic_sol k).1 (analytic_sol k).2
  have n₀ : n 0 = 0 := by simp [n,row,v₀]
  have d₀ : d 0 = 1 := by simp [d,row,t₀,gap]
  have nz := d₀.trans_ne one_ne_zero
  let f := fun z => n z / d z
  have p : D (-I) f 0 = 1 := by
    have a : D (-I) n 0 = 1 := by
      rw [row_z j.self_of_nhds.1.differentiableAt j.self_of_nhds.2.differentiableAt]
      simp [u₀]
    rw [quotient (h.differentiableAt (by norm_num)) (g.differentiableAt (by norm_num)) nz,
      d₀,n₀,zero_div,zero_mul,add_zero,one_mul] at a
    exact a
  have b : D I f =ᶠ[𝓝 0] fun z => D (-I) f z * B z := by
    filter_upwards [j,k,eq,g.continuousAt.eventually_ne nz,h.eventually (by norm_num),
      g.eventually (by norm_num)] with z a c e nd hn hd
    have r : B z = gap z ^ 2 * conj (H z) := by
      rw [e,real_smul,Complex.star_def,gap,mul_conj,normSq_eq_norm_sq]
      push_cast
      rfl
    rw [r]
    exact quotient_bel (hn.differentiableAt (by norm_num)) (hd.differentiableAt (by norm_num))
      nd (row_equation a.1 a.2) (row_equation c.1 c.2)
  exact ⟨f,by simp [f,n₀],by simp only [f,div_eq_mul_inv]; exact h.mul (g.inv nz),iso_inj small p b.self_of_nhds,b⟩

#print axioms coordinate
end
end Bolza.Quasi.Surface.Curv
