import NTReflect
import UArc
import WNormal
import VUniformization

/-! The numerical reflection is exactly the arithmetic reflection.
On each side the two maps fix an arc. Conjugating the outputs gives
holomorphic maps to which the identity theorem applies. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 37000

open scoped ComplexConjugate
open Filter _root_.Metric Hurwitz ComplexColumn Symmetry.Projective

def mirrorMap (s : Wall) (z : ℂ) := swap ((DeckFrame.wall s).atZ (swap z))

theorem mirror_in (s : Wall) {z : ℂ} (h : ‖z‖ < 1) : ‖mirrorMap s z‖ < 1 :=
  swap_maps ((DeckFrame.wall s).maps (swap_maps h))

private theorem mirror_hol (s : Wall) :
    AnalyticOnNhd ℂ (fun z => conj (mirrorMap s z)) (ball 0 1) := by
  have e (x : ℂ) : conj (swap x) = Hurwitz.shift.atZ x := by
    simp [swap,Motion.atZ,Hurwitz.shift,map_div₀]
  have a : (DeckFrame.wall s).pos = false := by fin_cases s <;> rfl
  simp only [mirrorMap,← DeckFrame.motion_act,direct_value,a,Bool.false_eq_true,if_false,e]
  have d : DifferentiableOn ℂ (fun z => Hurwitz.shift.atZ
      ((DeckFrame.wall s).motion.atZ (Hurwitz.shift.atZ z))) (ball 0 1) := by
    intro z hz
    have h : ‖z‖ < 1 := by simpa [mem_ball] using hz
    have k := Hurwitz.shift.maps h
    have l := (DeckFrame.wall s).motion.maps k
    exact ((Hurwitz.shift.jac l).differentiableAt.comp z
      (((DeckFrame.wall s).motion.jac k).differentiableAt.comp z
      (Hurwitz.shift.jac h).differentiableAt)).differentiableWithinAt
  exact fun _ m => d.analyticAt (isOpen_ball.mem_nhds m)

private theorem glass_hol (s : Wall) :
    AnalyticOnNhd ℂ (fun z => conj (Glass.change s z)) (ball 0 1) := by
  by_cases h : s = 2
  · simp only [Glass.change,h,if_true,Glass.invCircle,map_sub,map_add,map_div₀,map_pow,
      Complex.conj_ofReal,starRingEnd_self_apply]
    intro z m
    have ne : z - (Column.ht : ℂ) ≠ 0 := by
      intro e
      have k : ‖z‖ < 1 := by simpa [mem_ball] using m
      rw [sub_eq_zero.mp e,Complex.norm_real,Real.norm_eq_abs] at k
      linarith only [(abs_lt.mp k).2,Column.height.1]
    exact analyticAt_const.add (analyticAt_const.div (analyticAt_id.sub analyticAt_const) ne)
  · simp only [Glass.change,if_neg h,map_mul,starRingEnd_self_apply]
    exact fun _ _ => analyticAt_const.mul analyticAt_id

theorem identify_mirror (fixed : ∀ s : Wall, ∀ {z : ℂ}, ‖z‖ < 1 → onEdge s z →
    Glass.change s z = z) (s : Wall) {z : ℂ} (h : ‖z‖ < 1) :
    mirrorMap s z = Glass.change s z := by
  obtain ⟨x,hx,a⟩ := Hurwitz.arc s
  apply (starRingEnd ℂ).injective
  refine (mirror_hol s).eqOn_of_preconnected_of_frequently_eq (glass_hol s)
    (convex_ball (0:ℂ) 1).isPreconnected (by simpa [mem_ball] using hx) ?_
      (by simpa [mem_ball] using h)
  apply a.mono
  rintro t ⟨ht,he⟩
  rw [mirrorMap,(wall_iff s ht.1).mpr he,swap_involution ht.1,fixed s ht.1 he]

#print axioms identify_mirror
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
