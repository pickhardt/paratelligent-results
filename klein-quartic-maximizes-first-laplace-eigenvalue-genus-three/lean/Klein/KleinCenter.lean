import KleinOverlap

/-! # Contact implies equality of the footpoints on the core geodesic

Centering each of the two normal diameters takes its reflected pair
to a pair of opposite disk points. A disk motion matching such pairs
must fix their midpoint. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 38000
variable {g : ℝ}
open Hurwitz Real
open scoped ComplexConjugate
open private right_inverse from XTransfer
open private W_signed from KleinDistance

private def vertical (r : ℝ) : ℂ := W (0,arctan (sinh r))
private def placement (s : ℝ) := anchor.comp (boost s)

private theorem vertical_in (r : ℝ) : ‖vertical r‖ < 1 := W_inside _

private theorem cayley_inv (z : ℂ) (h : z ≠ 0) : cayley z⁻¹ = -cayley z := by
  rw [cayley,cayley,← one_div,div_sub_one h,div_add_one h,div_div_div_cancel_right₀ h,
    ← neg_div,neg_sub,add_comm (1:ℂ) z]

private theorem vertical_neg (r : ℝ) : vertical (-r) = -vertical r := by
  have a (y : ℝ) : Strip.height (-y) = -Strip.height y := by
    unfold Strip.height
    rw [mul_neg,←sub_eq_add_neg,sub_neg_eq_add]
    ring
  rw [vertical,vertical,sinh_neg,arctan_neg,W_cayley,W_cayley]
  simp only [a,Complex.ofReal_zero,zero_add,Complex.ofReal_neg,neg_mul,Complex.exp_neg,
    cayley_inv _ (Complex.exp_ne_zero _)]

private theorem vertical_zero : vertical 0 = 0 := by
  rw [vertical,sinh_zero,arctan_zero,W_axis]
  simp

private theorem placed (s r : ℝ) : (placement s).atZ (vertical r) = pointR s r := by
  rw [placement,Motion.comp_apply _ _ (vertical_in r)]
  change anchor.atZ ((boost s).atZ (vertical r)) = anchor.atZ (W (s,arctan (sinh r)))
  apply congrArg anchor.atZ
  have h := vertical_in r
  rw [vertical,W_cayley] at h
  rw [vertical,W_cayley,boost_apply s _ h
    (exp_ne W Strip.height W_cayley W_inside (0,arctan (sinh r))),W_cayley]
  simp only [Complex.ofReal_zero,zero_add,Complex.exp_add,Complex.ofReal_exp]

private theorem pair_center (p : Motion) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (a : p.atZ z = w) (b : p.atZ (-z) = -w) : p.atZ 0 = 0 := by
  have e := p.mul_at hz
  have f := p.mul_at (show ‖-z‖ < 1 by rwa [norm_neg])
  rw [a,Motion.den] at e
  rw [b,Motion.den] at f
  have l : conj p.origin * (p.phase * z) * w = p.origin := by
    linear_combination (e+f)/2
  rw [p.zero]
  by_contra c
  have m := congrArg norm l
  rw [norm_mul,norm_mul,norm_mul,p.unit,one_mul,Complex.norm_conj,mul_assoc] at m
  have k := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg z) hz hw.le
  exact (mul_lt_of_lt_one_right (norm_pos_iff.mpr c) k).ne m

theorem center_contact {k : Motion} (hk : k ∈ gamma) {s r t u : ℝ}
    (hr : |r| ≤ 0.98) (hu : |u| ≤ 0.98) (h : k.atZ (pointR s r) = pointR t u) :
    k.atZ (pointR s 0) = pointR t 0 := by
  obtain ⟨q,hq⟩ := right_inverse (placement t)
  let m := k.comp (placement s)
  have eq (a b : ℝ) (e : k.atZ (pointR s a) = pointR t b) :
      (q.comp m).atZ (vertical a) = vertical b := by
    have v := vertical_in a
    rw [Motion.comp_apply _ _ v]
    apply (placement t).injective_at (q.maps (m.maps v)) (vertical_in b)
    rw [hq _ (m.maps v),show m = k.comp (placement s) from rfl,Motion.comp_apply _ _ v,
      placed,placed,e]
  have f := eq (-r) (-u) (one_contact hk hr hu h)
  rw [vertical_neg,vertical_neg] at f
  have p := pair_center _ (vertical_in r) (vertical_in u) (eq r u h) f
  have v := vertical_in 0
  rw [← vertical_zero,Motion.comp_apply _ _ v] at p
  have e := congrArg (placement t).atZ p
  rw [hq _ (m.maps v)] at e
  rw [← placed s 0,← placed t 0]
  exact (k.comp_apply (placement s) v).symm.trans e

theorem pointR_injective {s r u : ℝ} (hr : |r| ≤ 0.98) (hu : |u| ≤ 0.98)
    (h : pointR s r = pointR s u) : r = u := by
  let z := W (s,arctan (sinh u))
  have v : W (s,arctan (sinh r)) = z :=
    anchor.injective_at (W_inside _) (W_inside _) h
  have e := W_signed s r hr
  have a : 2*z.im = sinh u * (1-‖z‖^2) := W_signed s u hu
  rw [v] at e
  have k : ‖z‖ < 1 := W_inside _
  have l : 0 < 1-‖z‖^2 := by nlinarith only [k,norm_nonneg z]
  exact sinh_strictMono.injective (mul_right_cancel₀ l.ne' (e.symm.trans a))

#print axioms center_contact
#print axioms pointR_injective
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
