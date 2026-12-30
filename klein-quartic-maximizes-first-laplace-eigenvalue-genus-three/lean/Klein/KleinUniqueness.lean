import XReturn
import Mathlib.Topology.Connected.Clopen
/-! Uniqueness of lifts into the unit disk for the fixed deck group. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric

open private close_eq from XMotion
open private right_inverse from XTransfer

theorem agree_disk {u v : ℂ → ℂ}
    (c : ∀ x, ‖x‖ < 1 → ContinuousAt u x) (d : ∀ x, ‖x‖ < 1 → ContinuousAt v x)
    (a : ∀ x, ‖x‖ < 1 → ‖u x‖ < 1) (b : ∀ x, ‖x‖ < 1 → ‖v x‖ < 1)
    (e : ∀ x, ‖x‖ < 1 → Related gamma (u x) (v x))
    {x : ℂ} (hx : ‖x‖ < 1) (h : u x = v x) {y : ℂ} (hy : ‖y‖ < 1) : u y = v y := by
  have l : ∀ z ∈ ball (0:ℂ) 1, ∀ᶠ t in 𝓝[ball (0:ℂ) 1] z, u z = v z ↔ u t = v t := by
    intro z hz
    have k := mem_ball_zero_iff.mp hz
    have p := c z k
    have q := d z k
    by_cases m : u z = v z
    · have r := b z k
      have f : 0 < 1-‖v z‖^2 := by nlinarith only [r,norm_nonneg (v z)]
      have w : ContinuousAt (fun t => (1-‖u t‖^2)*(1-‖v t‖^2) - ‖u t-v t‖^2) z :=
        ((continuousAt_const.sub (p.norm.pow 2)).mul
          (continuousAt_const.sub (q.norm.pow 2))).sub ((p.sub q).norm.pow 2)
      have j : 0 < (1-‖u z‖^2)*(1-‖v z‖^2) - ‖u z-v z‖^2 := by simpa [m] using mul_pos f f
      filter_upwards [self_mem_nhdsWithin,
        (w.eventually (lt_mem_nhds j)).filter_mono nhdsWithin_le_nhds] with t ht m'
      have k' := mem_ball_zero_iff.mp ht
      exact iff_of_true m (close_eq (a _ k') (b _ k') (e _ k') (sub_pos.mp m'))
    · filter_upwards [((p.sub q).eventually_ne (sub_ne_zero.mpr m)).filter_mono
        nhdsWithin_le_nhds] with t ht using iff_of_false m (sub_ne_zero.mp ht)
  exact ((convex_ball (0:ℂ) (1:ℝ)).isPreconnected.induction₂
    (fun z t => u z = v z ↔ u t = v t) l (fun _ _ _ _ _ _ => Iff.trans)
    (fun _ _ _ _ => Iff.symm) (mem_ball_zero_iff.mpr hx) (mem_ball_zero_iff.mpr hy)).mp h

def retreat := (right_inverse anchor).choose
def reflected (w : ℂ) := anchor.atZ (conj (retreat.atZ w))

theorem retreat_on {z : ℂ} (h : ‖z‖ < 1) : retreat.atZ (anchor.atZ z) = z :=
  anchor.injective_at (retreat.maps (anchor.maps h)) h
    ((right_inverse anchor).choose_spec _ (anchor.maps h))

theorem reflect_axis {z : ℂ} (h : ‖z‖ < 1) :
    reflected (anchor.atZ z) = anchor.atZ (conj z) := by rw [reflected,retreat_on h]

theorem reflect_in {z : ℂ} (h : ‖z‖ < 1) : ‖reflected z‖ < 1 :=
  anchor.maps (by rw [Complex.norm_conj]; exact retreat.maps h)

theorem reflect_cont {z : ℂ} (h : ‖z‖ < 1) : ContinuousAt reflected z := by
  have k : ‖conj (retreat.atZ z)‖ < 1 := by rw [Complex.norm_conj]; exact retreat.maps h
  change ContinuousAt (anchor.atZ ∘ ((starRingEnd ℂ) ∘ retreat.atZ)) z
  have a : ContinuousAt ((starRingEnd ℂ) ∘ retreat.atZ) z :=
    ContinuousAt.comp (f := retreat.atZ) (g := starRingEnd ℂ)
      Complex.continuous_conj.continuousAt (retreat.jac h).continuousAt
  exact ContinuousAt.comp (f := ((starRingEnd ℂ) ∘ retreat.atZ)) (g := anchor.atZ)
    (anchor.jac k).continuousAt a

#print axioms agree_disk
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
