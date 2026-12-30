import PeriodSymAtlas

/-! Analyticity in the ambient plane coordinates. At x = 1 the
fractional-linear formula uses the reciprocal target chart, and at
infinity it uses the reciprocal source chart. -/
namespace Bolza.PeriodSym.Curve
noncomputable section
open Complex (I)
open Topology Filter
set_option maxHeartbeats 1800000

private theorem scale_analytic (F : Point → Point) (m : Affine → Affine)
    (a b : ℂ) (ha : a ≠ 0) (hn : F none = none)
    (h : ∀ r, F (some r) = some (m r))
    (hx : ∀ r, (m r).x = a*r.x) (hy : ∀ r, (m r).y = b*r.y) (p : Point) :
    AnalyticLiftAt F p := by
  cases p with
  | some r =>
    refine ⟨false,false,(r.x,r.y),fun z => (a*z.1,b*z.2),.base r,
      (analyticAt_const.mul analyticAt_fst).prod (analyticAt_const.mul analyticAt_snd),?_⟩
    apply Eventually.of_forall
    intro z q e
    cases e with
    | base r =>
      rw [h]
      simpa only [hx,hy] using Coordinates.base (m r)
  | none =>
    refine ⟨true,true,(0,0),fun z => (z.1/a,b*z.2/a^3),.pole,?_,?_⟩
    · exact (analyticAt_fst.fun_div analyticAt_const ha).prod
        ((analyticAt_const.mul analyticAt_snd).fun_div analyticAt_const (pow_ne_zero _ ha))
    apply Eventually.of_forall
    intro z q e
    cases e with
    | pole => simpa [hn] using Coordinates.pole
    | other r hr =>
      rw [h]
      have h₁ : (m r).x ≠ 0 := by rw [hx]; exact mul_ne_zero ha hr
      have eq : ((reciprocal (r.x,r.y)).1/a,b*(reciprocal (r.x,r.y)).2/a^3) =
          reciprocal ((m r).x,(m r).y) := by
        rw [hx,hy]
        apply Prod.ext <;> dsimp only [reciprocal] <;> field_simp
        · ring
        · left; ring
      change Coordinates true (some (m r)) ((reciprocal (r.x,r.y)).1/a,b*(reciprocal (r.x,r.y)).2/a^3)
      rw [eq]
      exact .other _ h₁

theorem spin_analytic (p : Point) : AnalyticLiftAt spinLift p :=
  scale_analytic spinLift turnPoint I ζ Complex.I_ne_zero rfl (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) p

theorem back_analytic (p : Point) : AnalyticLiftAt spinLift.symm p :=
  scale_analytic spinLift.symm backPoint I⁻¹ ζ⁻¹ (inv_ne_zero Complex.I_ne_zero) rfl
    (fun _ => rfl) (fun r => by change r.x/I = _; rw [div_eq_inv_mul])
    (fun r => by change r.y/ζ = _; rw [div_eq_inv_mul]) p

private theorem off_one (r : Affine) (h : r.x ≠ 1) :
    swapLift (some r) = some (partner r h) := by
  change exchange (some r) = some (partner r h)
  rw [exchange,dif_neg h]

private theorem at_one : swapLift (some root) = none := by
  change exchange (some root) = none
  rw [exchange,dif_pos (by rfl)]

private theorem finite_exchange (r : Affine) (h : r.x ≠ 1) :
    AnalyticLiftAt swapLift (some r) := by
  have hx := sub_ne_zero.mpr h
  refine ⟨false,false,(r.x,r.y),fun z => ((z.1+1)/(z.1-1),κ*z.2/(z.1-1)^3),.base r,?_,?_⟩
  · exact ((analyticAt_fst.add analyticAt_const).fun_div
      (analyticAt_fst.sub analyticAt_const) hx).prod
      ((analyticAt_const.mul analyticAt_snd).fun_div
      ((analyticAt_fst.sub analyticAt_const).pow 3) (pow_ne_zero _ hx))
  have h₁ : ∀ᶠ z : Coord in 𝓝 (r.x,r.y), z.1 ≠ 1 :=
    continuous_fst.continuousAt.eventually_ne h
  filter_upwards [h₁] with z hz
  intro q e
  cases e with
  | base p =>
    rw [off_one p hz]
    exact .base (partner p hz)

private theorem to_reciprocal (p : Affine) (h : p.x+1 ≠ 0) :
    Coordinates true (swapLift (some p)) ((p.x-1)/(p.x+1),κ*p.y/(p.x+1)^3) := by
  by_cases hx : p.x = 1
  · rw [eq_root p hx,at_one]
    simpa [root] using Coordinates.pole
  rw [off_one p hx]
  have h₁ : (partner p hx).x ≠ 0 := div_ne_zero h (sub_ne_zero.mpr hx)
  have h₂ := sub_ne_zero.mpr hx
  have eq : ((p.x-1)/(p.x+1),κ*p.y/(p.x+1)^3) =
      reciprocal ((partner p hx).x,(partner p hx).y) := by
    apply Prod.ext <;> dsimp only [reciprocal,partner,swap] <;> field_simp
  rw [eq]
  exact .other _ h₁

private theorem from_reciprocal (p : Affine) (hx : p.x ≠ 0) (h : 1-1/p.x ≠ 0) :
    Coordinates false (swapLift (some p))
      ((1+1/p.x)/(1-1/p.x),κ*(p.y/p.x^3)/(1-1/p.x)^3) := by
  have h₁ : p.x ≠ 1 := by intro e; simp [e] at h
  rw [off_one p h₁]
  have h₂ := sub_ne_zero.mpr h₁
  have eq : ((1+1/p.x)/(1-1/p.x),κ*(p.y/p.x^3)/(1-1/p.x)^3) =
      ((partner p h₁).x,(partner p h₁).y) := by
    apply Prod.ext <;> dsimp only [partner,swap] <;> field_simp
  rw [eq]
  exact .base _

theorem swap_analytic (p : Point) : AnalyticLiftAt swapLift p := by
  cases p with
  | some r =>
    by_cases h : r.x = 1
    · rw [eq_root r h]
      refine ⟨false,true,(1,0),fun z => ((z.1-1)/(z.1+1),κ*z.2/(z.1+1)^3),.base root,?_,?_⟩
      · exact ((analyticAt_fst.sub analyticAt_const).fun_div
          (analyticAt_fst.add analyticAt_const) (by norm_num)).prod
          ((analyticAt_const.mul analyticAt_snd).fun_div
          ((analyticAt_fst.add analyticAt_const).pow 3) (by norm_num))
      have h₁ : ∀ᶠ z : Coord in 𝓝 (1,0), z.1+1 ≠ 0 :=
        (continuous_fst.add continuous_const).continuousAt.eventually_ne (by norm_num)
      filter_upwards [h₁] with z hz
      intro q e
      cases e with
      | base t => exact to_reciprocal t hz
    · exact finite_exchange r h
  | none =>
    refine ⟨true,false,(0,0),fun z => ((1+z.1)/(1-z.1),κ*z.2/(1-z.1)^3),.pole,?_,?_⟩
    · exact ((analyticAt_const.add analyticAt_fst).fun_div
        (analyticAt_const.sub analyticAt_fst) (by norm_num)).prod
        ((analyticAt_const.mul analyticAt_snd).fun_div
        ((analyticAt_const.sub analyticAt_fst).pow 3) (by norm_num))
    have h₁ : ∀ᶠ z : Coord in 𝓝 (0,0), 1-z.1 ≠ 0 :=
      (continuous_const.sub continuous_fst).continuousAt.eventually_ne (by norm_num)
    filter_upwards [h₁] with z hz
    intro q e
    cases e with
    | pole =>
      change Coordinates false (some root) _
      simpa [root] using Coordinates.base root
    | other t ht => exact from_reciprocal t ht hz

/-- Both lifts and their inverses are represented near every point
by restrictions of analytic maps of two complex variables. -/
theorem analytic_lifts (p : Point) :
    (AnalyticLiftAt spinLift p ∧ AnalyticLiftAt spinLift.symm p) ∧
    (AnalyticLiftAt swapLift p ∧ AnalyticLiftAt swapLift.symm p) :=
  ⟨⟨spin_analytic p,back_analytic p⟩,swap_analytic p,swap_analytic p⟩

#print axioms analytic_lifts
end
end Bolza.PeriodSym.Curve
