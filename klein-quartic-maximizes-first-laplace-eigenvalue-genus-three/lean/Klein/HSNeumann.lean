import GSTrace

/-! # A single-node Neumann mode and the normal-cylinder interface

The variational characterization and the single node belong to regular
Sturm–Liouville theory. The sign of the derivative is proved from the
weighted ODE here. On a finite-sheeted normal projection the integrability
of the squared test and of its product with the sheet count follows from
the ordinary area formula. The geometric input below is stated for
arbitrary clamped radial profiles, independently of the chosen mode. -/
namespace Klein.Sys
open MeasureTheory Real Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1900000

structure FirstMode where
  ξ : ℝ
  positive : 0 < ξ
  neumann : Neumann ξ
  y : ℝ → ℝ
  flux : ℝ → ℝ
  cont : Continuous y
  fluxCont : Continuous flux
  mode : ∀ r ∈ Icc (0:ℝ) R, HasDerivAt y (flux r / cosh r) r
  left : flux 0 = 0
  right : flux R = 0
  ode : ∀ r ∈ Icc (0:ℝ) R, HasDerivAt flux (-ξ * (y r * cosh r)) r
  node : ℝ
  inside : node ∈ Ioo (0:ℝ) R
  before : ∀ r ∈ Icc (0:ℝ) node, 0 ≤ y r
  after : ∀ r ∈ Icc node R, y r ≤ 0
  endpoint : y R ≠ 0

namespace FirstMode
variable (m : FirstMode)

theorem flux_nonpos (r : ℝ) (hr : r ∈ Icc (0:ℝ) R) : m.flux r ≤ 0 := by
  have p := m.positive
  rcases le_total r m.node with h|h
  · have sub : Icc 0 m.node ⊆ Icc (0:ℝ) R := Icc_subset_Icc le_rfl m.inside.2.le
    have anti : AntitoneOn m.flux (Icc (0:ℝ) m.node) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) m.fluxCont.continuousOn
        (f' := fun x => -m.ξ * (m.y x * cosh x))
      · intro x hx
        exact (m.ode x (sub (interior_subset hx))).hasDerivWithinAt
      · intro x hx
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr p.le)
          (mul_nonneg (m.before x (interior_subset hx)) (cosh_pos _).le)
    exact (anti (left_mem_Icc.mpr m.inside.1.le) ⟨hr.1,h⟩ hr.1).trans_eq m.left
  · have sub : Icc m.node R ⊆ Icc (0:ℝ) R := Icc_subset_Icc m.inside.1.le le_rfl
    have mono : MonotoneOn m.flux (Icc m.node R) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) m.fluxCont.continuousOn
        (f' := fun x => -m.ξ * (m.y x * cosh x))
      · intro x hx
        exact (m.ode x (sub (interior_subset hx))).hasDerivWithinAt
      · intro x hx
        exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr p.le)
          (mul_nonpos_of_nonpos_of_nonneg (m.after x (interior_subset hx)) (cosh_pos _).le)
    exact (mono ⟨h,hr.2⟩ (right_mem_Icc.mpr m.inside.2.le) hr.2).trans_eq m.right

theorem decreasing : AntitoneOn m.y (Icc (0:ℝ) R) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) m.cont.continuousOn
    (f' := fun r => m.flux r / cosh r)
  · intro r hr
    exact (m.mode r (interior_subset hr)).hasDerivWithinAt
  · intro r hr
    exact div_nonpos_of_nonpos_of_nonneg (m.flux_nonpos r (interior_subset hr)) (cosh_pos _).le
end FirstMode

structure Cylinder (X : Type) [MeasurableSpace X] (lam ell : ℝ) where
  μ : Measure X
  c : Cover X
  lengthPos : 0 < ell
  finite : ∃ B : ℝ, ∀ x, c.count x ≤ B
  project : ∀ f : ℝ → ℝ, Continuous f →
    Integrable (c.push f) μ ∧
    (∫ x, c.push f x ∂μ) = 2 * ell * (∫ r in (0:ℝ)..R, f r * cosh r)
  green : ∀ u g : ℝ → ℝ, Continuous u → Continuous g →
    (∀ r ∈ Icc (0:ℝ) R, HasDerivAt u (g r) r) → u R = 0 → g 0 = 0 → g R = 0 →
    ∃ avg slope : ℝ → ℝ, Continuous avg ∧ Continuous slope ∧
      (∀ r ∈ Icc (0:ℝ) R, HasDerivAt avg (slope r) r) ∧
      (∀ f : ℝ → ℝ, Continuous f →
        (∫ x, c.push u x * c.push f x ∂μ) =
          2 * ell * (∫ r in (0:ℝ)..R, avg r * (f r * cosh r))) ∧
      let E := 2 * ell * (∫ r in (0:ℝ)..R, g r * cosh r * slope r)
      0 ≤ E ∧ lam * ((∫ x, (c.push u x)^2 ∂μ) - (∫ x, c.push u x ∂μ)^2 / (8*π)) ≤ E

namespace Cylinder
variable {X : Type} [MeasurableSpace X] {lam ell : ℝ} (a : Cylinder X lam ell)

theorem bounded {u : ℝ → ℝ} (hu : Continuous u) : ∃ C, ∀ x, ‖a.c.push u x‖ ≤ C := by
  obtain ⟨B,hB⟩ := a.finite
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := R)).exists_bound_of_continuousOn hu.continuousOn
  refine ⟨B*max M 0,fun x => ?_⟩
  unfold Cover.push
  refine (norm_sum_le _ _).trans ?_
  have h := Finset.sum_le_card_nsmul (a.c.sheets x)
    (fun i => ‖u (a.c.radius x i)‖) (max M 0)
    (fun i hi => (hM _ (a.c.radial x i hi)).trans (le_max_left _ _))
  rw [nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hB x) (le_max_right _ _))

include a in
theorem tube (m : FirstMode) : Tube lam ell := by
  let u := fun r => m.y r + -m.y R
  let g := fun r => m.flux r / cosh r
  have hu : Continuous u := m.cont.add continuous_const
  have hg : Continuous g := m.fluxCont.div continuous_cosh (fun r => (cosh_pos r).ne')
  have deriv (r : ℝ) (hr : r ∈ Icc (0:ℝ) R) : HasDerivAt u (g r) r :=
    (m.mode _ hr).add_const _
  obtain ⟨avg,slope,h1,h2,h3,h4,h5,h6⟩ := a.green u g hu hg deriv
    (by simp [u]) (by simp [g,m.left]) (by simp [g,m.right])
  have countInt : Integrable a.c.count a.μ := by
    have e : a.c.count = a.c.push (fun _ => 1) := by
      funext x
      simp [Cover.count,Cover.push]
    rw [e]
    exact (a.project (fun _ => 1) continuous_const).1
  have test := (a.project u hu).1
  have b := a.bounded hu
  have neg : m.y R < 0 := lt_of_le_of_ne (m.after _ (right_mem_Icc.mpr m.inside.2.le)) m.endpoint
  refine ⟨X,inferInstance,⟨a.μ,a.c,a.lengthPos,m.ξ,m.positive,m.neumann,m.y,-m.y R,
    neg_pos.mpr neg,(neg_neg _).symm,m.decreasing,m.cont,a.project,
    countInt.bdd_mul test.aestronglyMeasurable b,?_,_,h5,m.flux,m.mode,m.fluxCont,
    m.left,m.right,m.ode,avg,slope,h1,h2,h3,h4,?_,h6⟩⟩
  · simpa only [sq] using test.bdd_mul test.aestronglyMeasurable b
  · congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le (by norm_num [R] : (0:ℝ) ≤ R)] at hr
    dsimp only [g]
    rw [(m.mode r hr).deriv]
end Cylinder
#print axioms Cylinder.tube
end
end Klein.Sys
