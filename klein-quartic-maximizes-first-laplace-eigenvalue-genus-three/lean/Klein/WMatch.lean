import WCapped
import NTReflect
import NTRadius

/-! # Matching the traces of reflected chamber fields

A reflection fixes every point of its supporting wall. Its derivative
reverses the normal, cancelling the sign in the second normal trace.
The comparison is local along each normal line, so the cutoff away
from the chamber has no effect. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas Filter
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4100000
set_option maxRecDepth 36000

private theorem reflected_deriv (s : Wall) (y : ℝ) (hy : |y| ≤ 1)
    (f g : ℂ → ℝ) (h : ContDiff ℝ 2 f)
    (m : ∀ z, ‖z‖ < 0.4 → ‖Glass.change s z‖ < 0.4 → g z = f (Glass.change s z)) :
    _root_.deriv (fun t => g (along (pt s y) (dir s y) t)) 0 =
      -_root_.deriv (fun t => f (along (pt s y) (dir s y) t)) 0 := by
  let z := pt s y
  let d := dir s y
  have r : ‖z‖ < 0.4 := (Glass.pointRadius s y hy).trans_lt (by norm_num)
  have a : HasDerivAt (along z d) d 0 := Jet.affine z d
  have b : HasDerivAt (Glass.change s ∘ along z d) (-d) 0 := (Glass.transport s y true).2
  have e : along z d 0 = z := by simp [along]
  have q : (Glass.change s ∘ along z d) 0 = z := by
    rw [Function.comp_apply,e]
    exact (Glass.transport s y true).1
  have i : ‖along z d 0‖ < 0.4 := e.symm ▸ r
  have j : ‖(Glass.change s ∘ along z d) 0‖ < 0.4 := q.symm ▸ r
  have u : g ∘ along z d =ᶠ[𝓝 0] f ∘ (Glass.change s ∘ along z d) := by
    filter_upwards [a.continuousAt.norm.eventually (gt_mem_nhds i),
      b.continuousAt.norm.eventually (gt_mem_nhds j)] with t ht hu
    exact m _ ht hu
  have v := (h.differentiable (by norm_num) z).hasFDerivAt
  change _root_.deriv (g ∘ along z d) 0 = -_root_.deriv (f ∘ along z d) 0
  rw [u.deriv_eq,(v.comp_hasDerivAt_of_eq 0 b q.symm).deriv,
    (v.comp_hasDerivAt_of_eq 0 a e.symm).deriv,map_neg]

theorem match_jet (P : RealField) (h : ∀ i, ContDiff ℝ 2 (P i))
    (m : ∀ (i : Atlas.Face) (s : Atlas.Wall) (z : ℂ), ‖z‖ < 0.4 →
      ‖Glass.change s z‖ < 0.4 → P (Atlas.reflect false s i) z = P i (Glass.change s z))
    (w : D) (j : HasJet P w.val) : Matches w.val := by
  intro b
  apply Lp.ext
  filter_upwards [j.left b,j.right b] with p l r
  refine l.trans (Eq.trans ?_ r.symm)
  let i := segments.face p
  let s := segments.wall p
  let y := segments.y p
  have hy : |y| ≤ 1 := segments.range_y p
  cases b
  · have t : ‖pt s y‖ < 0.4 := (Glass.pointRadius s y hy).trans_lt (by norm_num)
    have e := (Glass.transport s y true).1
    change P i (pt s y) = P (reflect false s i) (pt s y)
    rw [m i s _ t (by rw [e];exact t),e]
  · have v := reflected_deriv s y hy (P i) (P (reflect false s i)) (h i) (m i s)
    simp only [rtraceAt,if_true,reverse]
    rw [v,mul_neg,neg_neg]

#print axioms match_jet
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
