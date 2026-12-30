import KleinAxis
import KleinCenter
import KleinPerturb
import KleinSeams
import VUniformization

/-! # Primitivity and injectivity of the entire mirror band
The only quotient information used for injectivity is the seam
theorem on open sides. A simultaneous perturbation into open sides
handles the vertices, including the cut between L and 0. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric


private theorem eq_away (u : EdgeModel) {s t : ℝ} (hs : away s) (ht : away t)
    (h : Related gamma (pointR s 0) (pointR t 0)) : s = t := by
  obtain ⟨n,hn,y,hy,rfl⟩ := station_open _ hs.1 hs.2
  obtain ⟨m,hm,z,hz,rfl⟩ := station_open _ ht.1 ht.2
  rw [pointR,pointR,Real.sinh_zero,Real.arctan_zero] at h
  exact open_seam u n m hn hm y z hy hz h

private theorem ordered_core (u : EdgeModel) {s t : ℝ} (hs : s ∈ Set.Ioc 0 (mark 18))
    (ht : t ∈ Set.Ioc 0 (mark 18)) (h : Related gamma (pointR s 0) (pointR t 0)) :
    s ≤ t := by
  by_contra! lt
  obtain ⟨k,hk,e⟩ := h
  obtain ⟨x,a,b,c,d⟩ := move_left hs ht lt
  rcases shift_alternative hk e x with p|p
  · exact lt.ne (add_right_cancel (eq_away u a b ⟨k,hk,p⟩)).symm
  · exact d.ne (eq_away u a c ⟨k,hk,p⟩).symm

theorem primitive_core (u : EdgeModel) {s t : ℝ} (hs : s ∈ Set.Ioc 0 (mark 18))
    (ht : t ∈ Set.Ioc 0 (mark 18)) (h : Related gamma (pointR s 0) (pointR t 0)) :
    s = t :=
  le_antisymm (ordered_core u hs ht h)
    (ordered_core u ht hs (orbit_symm (in_band s 0) h))

theorem primitive_period (u : EdgeModel) {d : ℝ} (p : 0 < d)
    (h : ∀ s, Related gamma (pointR (s+d) 0) (pointR s 0)) : mark 18 ≤ d := by
  by_contra! j
  let s := (mark 18 - d) / 2
  have a : s ∈ Set.Ioc 0 (mark 18) := by
    unfold s
    constructor <;> linarith
  have b : s+d ∈ Set.Ioc 0 (mark 18) := by
    unfold s
    constructor <;> linarith
  exact (ne_of_gt (lt_add_of_pos_right s p)) (primitive_core u b a (h s))

theorem band_injective (e : EdgeModel) {s t r u : ℝ}
    (hs : s ∈ Set.Ioc 0 (mark 18)) (ht : t ∈ Set.Ioc 0 (mark 18))
    (hr : |r| ≤ 0.98) (hu : |u| ≤ 0.98)
    (h : Related gamma (pointR s r) (pointR t u)) : s = t ∧ r = u := by
  obtain ⟨k,hk,a⟩ := h
  have b := center_contact hk hr hu a
  obtain rfl := primitive_core e hs ht ⟨k,hk,b⟩
  exact ⟨rfl,pointR_injective hr hu ((deck_fixed hk (in_band s 0) b (in_band s r)).symm.trans a)⟩

def signedBand := Set.Ioc (0:ℝ) (mark 18) ×ˢ Set.Icc (-0.98:ℝ) 0.98

theorem quartic_band (u : UpperUniformization) :
    Set.InjOn (fun x : ℝ × ℝ => u.p (upperPoint (pointR x.1 x.2))) signedBand := by
  intro x hx y hy h
  have r := (u.data.exact_fibers (in_band x.1 x.2) (in_band y.1 y.2)).mp h
  obtain ⟨a,b⟩ := band_injective u.data.edge hx.1 hy.1 (abs_le.mpr hx.2) (abs_le.mpr hy.2) r
  exact Prod.ext a b

#print axioms primitive_core
#print axioms primitive_period
#print axioms band_injective
#print axioms quartic_band
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
