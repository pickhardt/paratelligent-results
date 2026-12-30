import NSteklov

/-! # Integration by parts on the tubes of a competitor
The mass and energy of a tube function against any test function are limits of
one-dimensional integrals against smooth functions of the distance. -/
namespace Klein.Fuchs
open MeasureTheory Set Topology Filter
open Primitive.Lifted
open Torus (box)
open Spline (regular)
open Spline.Cylinder (Divergence)
open Spline.Deck.Patches.Window (band eval)
open Spline.Deck.Patches.Window.Restrictions
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

open Classical in
/-- An integral over one period, folded onto positive distances. -/
theorem fold {L : ℝ} (hL : 0 ≤ L) {φ : ℝ → ℝ} {ψ : V → ℝ} (zero : ∀ x ∉ band, φ x = 0)
    (I : Integrable (fun p : V => if p.2 ∈ Ico 0 L then φ p.1*ψ p else 0) volume) :
    (∫ p : V, if p.2 ∈ Ico 0 L then φ p.1*ψ p else 0) =
      ∫ x in (0:ℝ)..2.5, (φ x*(∫ t in (0:ℝ)..L, ψ (x,t))+φ (-x)*∫ t in (0:ℝ)..L, ψ (-x,t)) := by
  let g (x : ℝ) : ℝ := φ x*∫ t in (0:ℝ)..L, ψ (x,t)
  have inner (x : ℝ) : (∫ t, if t ∈ Ico 0 L then φ x*ψ (x,t) else 0) = g x := by
    have e : (fun t => if t ∈ Ico 0 L then φ x*ψ (x,t) else 0) = (Ico 0 L).indicator fun t => φ x*ψ (x,t) := by
      funext t; rw [indicator_apply]
    rw [e,integral_indicator measurableSet_Ico,integral_const_mul,Measure.restrict_congr_set Ico_ae_eq_Ioc,
      ←intervalIntegral.integral_of_le hL]
  rw [Measure.volume_eq_prod ℝ ℝ] at I ⊢
  have ig : Integrable g volume := by
    have := I.integral_prod_left
    simp only [inner] at this
    exact this
  rw [integral_prod _ I]
  simp only [inner]
  have ig' : Integrable (fun x => g (-x)) volume := ig.comp_neg
  have half : (∫ x, g x) = ∫ x in Ioi (0:ℝ), (g x+g (-x)) := by
    rw [integral_add ig.integrableOn ig'.integrableOn,integral_comp_neg_Ioi (0:ℝ) g,neg_zero,add_comm]
    exact (intervalIntegral.integral_Iic_add_Ioi ig.integrableOn ig.integrableOn).symm
  rw [half,intervalIntegral.integral_of_le (by norm_num)]
  apply setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
  intro x hx
  have h : 2.5 < x := by
    by_contra k; exact hx.2 ⟨hx.1,not_lt.mp k⟩
  have a : x ∉ band := fun k => absurd k.2 (not_le.mpr h)
  have b : -x ∉ band := fun k => by linarith [k.1]
  simp only [g,zero x a,zero (-x) b,zero_mul,add_zero]

variable {S : SurfaceGroup} {l : ℕ → ℝ} (G : Geodesics S l) (h : GenusThree S) (H : Homology G)
include h

theorem mass_value (B : @Spline.Deck.Patches.Window.Geometry l H.cycles.toFamily S.borel (h.area G.loops)) (i : ℕ) (hi : l i/2 ∈ box)
    {u : S.Point → ℝ} (hu : Tame S u) {b : Spline.Field} (hb : regular b) :
    ∫ x, u x*B.single i hi b x ∂h.area G.loops =
      ∫ x in (0:ℝ)..2.5, mean ((u ∘ S.project) ∘ tube G i) (l i) x*eval b x := by
  obtain ⟨_,I,e⟩ := unfold_mass G h H B i hi hu hb
  have c := (cylinder_tame G h i hu).continuous
  refine (e.trans (integral_congr_ae (.of_forall fun p => ?_))).trans
    (fold (φ := wave b) (ψ := (u ∘ S.project) ∘ tube G i) (G.positive i).le (fun x hx => if_neg hx)
      (I.congr (.of_forall fun p => ?_))) |>.trans ?_
  · dsimp only; split_ifs <;> ring
  · dsimp only; split_ifs <;> ring
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (by norm_num)] at hx
  have k : x ∈ band := ⟨by linarith [hx.1],hx.2⟩
  change wave b x*_+wave b (-x)*_ = _
  have int (y : ℝ) : IntervalIntegrable (fun t => ((u ∘ S.project) ∘ tube G i) (y,t)) volume 0 (l i) :=
    (c.comp (by fun_prop : Continuous fun t : ℝ => ((y,t):V))).intervalIntegrable _ _
  rw [wave_even,wave,if_pos k,mean,intervalIntegral.integral_add (int x) (int (-x))]
  ring

theorem energy_value (B : @Spline.Deck.Patches.Window.Geometry l H.cycles.toFamily S.borel (h.area G.loops)) (i : ℕ) (hi : l i/2 ∈ box)
    {u : S.Point → ℝ} (hu : Tame S u) {f j b : Spline.Field} (d : Divergence f j b) :
    h.form G.loops u (B.single i hi f) =
      ∫ x in (0:ℝ)..2.5, (flow ((u ∘ S.project) ∘ tube G i) (l i) x-flow ((u ∘ S.project) ∘ tube G i) (l i) (-x))*eval j x := by
  obtain ⟨I,e⟩ := unfold_energy G h H B i hi hu d
  rw [e,fold (φ := fun x => (1+x^2)*slope j x) (ψ := fun p => fderiv ℝ ((u ∘ S.project) ∘ tube G i) p (1,0)) (G.positive i).le
    (fun x hx => by simp [slope,hx]) I]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (by norm_num)] at hx
  have k : x ∈ band := ⟨by linarith [hx.1],hx.2⟩
  have q : (1+x^2)*slope j x = eval j x := by
    rw [slope,if_pos k,if_pos hx.1,one_mul]; field_simp
  change (1+x^2)*slope j x*_+(1+(-x)^2)*slope j (-x)*_ = _
  rw [neg_sq,slope_odd d,mul_neg,q]
  change eval j x*flow _ _ x+-eval j x*flow _ _ (-x) = _
  ring

theorem flux_regular {f j b : Spline.Field} (d : Divergence f j b) : regular j := fun n hn => by
  have _ := h
  have c : Continuous fun x : ℝ => j n (6*x-n) := continuous_iff_continuousAt.mpr fun x => (panel_deriv d hn x).2.continuousAt
  have := c.comp (by fun_prop : Continuous fun y : ℝ => (y+n)/6)
  convert this using 1
  funext y; simp only [Function.comp_apply]; congr 1; ring

/-- The restriction limits hold on every tube. -/
def pullback (B : @Spline.Deck.Patches.Window.Geometry l H.cycles.toFamily S.borel (h.area G.loops)) :
    Spline.Deck.Patches.Window.Pullback (C := H.cycles.toFamily) (h.pairing H) B where
  H i u := approx ((u ∘ S.project) ∘ tube G i) (l i)
  smooth i _ hu n := approx_smooth (cylinder_tame G h i hu) n
  member i hi _ _ _ d := single_tame G h.discrete H B i hi d
  mass_limit i hi u hu b hb := by
    refine ⟨(unfold_mass G h H B i hi hu hb).1,?_⟩
    have := source_limit (L := l i) (cylinder_tame G h i hu) hb
    rw [←mass_value G h H B i hi hu hb] at this
    exact this
  energy_limit i hi u hu f j b d := by
    have := energy_limit (cylinder_tame G h i hu) (G.positive i).le (flux_regular h d)
    rw [←energy_value G h H B i hi hu d] at this
    exact this

#print axioms pullback
end
end Klein.Fuchs
