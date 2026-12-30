import DGeodesic

/-! # Subdivision at a prescribed length

A plane through the desired point can be specified without computing
a unit tangent. Along the segment from p to q, the ratio of the Lorentz
pairings with p and q is strictly increasing. The corresponding linear
equation selects the desired subdivision point, which satisfies all six
tile inequalities by convexity.
-/
namespace Klein.Hexagonal
open UnitVector Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2300000

private theorem cosh_strict_on_ray {s t : ℝ} (hs : 0 ≤ s) (h : s < t) : cosh s < cosh t := by
  rw [cosh_lt_cosh, abs_of_nonneg hs, abs_of_nonneg (hs.trans h.le)]
  exact h

theorem plane_split_at (p q : UnitVector) (t : ℝ) (ht : 0 ≤ t) (hle : t ≤ dist p q) :
    ∃ r : UnitVector, PlaneMix p q r ∧ dist p r = t ∧ dist r q = dist p q - t := by
  let d := dist p q
  have hu : 0 ≤ d-t := sub_nonneg.mpr hle
  let f := fun r : UnitVector => cosh t * pair q r - cosh (d-t) * pair p r
  have hf : PlaneLinear f := by
    refine ⟨cosh t * q.time - cosh (d-t) * p.time,
      cosh (d-t) * p.x - cosh t * q.x, cosh (d-t) * p.y - cosh t * q.y,fun r => ?_⟩
    unfold f pair
    ring
  have hp : 0 ≤ f p := by
    have h : cosh (d-t) ≤ cosh d := by
      rw [cosh_le_cosh,abs_of_nonneg hu,abs_of_nonneg (show 0 ≤ d from dist_nonneg)]
      exact sub_le_self _ ht
    have e : pair q p = cosh d := by rw [← cosh_dist,dist_comm]
    unfold f
    rw [UnitVector.self,e,mul_one,sub_nonneg]
    exact h.trans (le_mul_of_one_le_left (cosh_pos _).le (one_le_cosh _))
  have hq : f q ≤ 0 := by
    have h : cosh t ≤ cosh d := by
      rw [cosh_le_cosh,abs_of_nonneg ht,abs_of_nonneg (show 0 ≤ d from dist_nonneg)]
      exact hle
    unfold f
    rw [UnitVector.self,mul_one,← cosh_dist,sub_nonpos]
    exact h.trans (le_mul_of_one_le_left (cosh_pos _).le (one_le_cosh _))
  obtain ⟨r,hr,hm⟩ := split_mix p q f hf hp hq
  have hsum : dist p r + dist r q = d := hm.split
  unfold f at hr
  rw [sub_eq_zero,← cosh_dist,← cosh_dist,dist_comm q r] at hr
  have he : dist p r = t := by
    rcases lt_trichotomy (dist p r) t with h|h|h
    · have u := cosh_strict_on_ray dist_nonneg h
      have v := cosh_strict_on_ray hu (show d-t < dist r q by linarith only [hsum,h])
      rw [mul_comm (cosh (d-t))] at hr
      exact False.elim (((mul_lt_mul_of_pos_right u (cosh_pos _)).trans (mul_lt_mul_of_pos_left v (cosh_pos _))).ne hr.symm)
    · exact h
    · have u := cosh_strict_on_ray ht h
      have v := cosh_strict_on_ray dist_nonneg (show dist r q < d-t by linarith only [hsum,h])
      rw [mul_comm (cosh (d-t))] at hr
      exact False.elim (((mul_lt_mul_of_pos_right u (cosh_pos _)).trans (mul_lt_mul_of_pos_left v (cosh_pos _))).ne hr)
  exact ⟨r,hm,he,by rw [he] at hsum; exact eq_sub_of_add_eq' hsum⟩

theorem tile_split_exact {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (x y : Hull) (t : ℝ) (ht : 0 ≤ t) (hle : t ≤ chordCost (tile a b c) x y) :
    ∃ z : Hull, chordCost (tile a b c) x z = t ∧
      chordCost (tile a b c) z y = chordCost (tile a b c) x y - t := by
  simp only [chord_develop,← plane_dist] at hle ⊢
  obtain ⟨r,hm,h₁,h₂⟩ := plane_split_at _ _ t ht hle
  have k : r ∈ Set.range (develop (tile a b c)) := by
    apply (tile_halfplanes ha hb hc _).mpr
    exact fun i => hm.nonneg (linear_support _ _ _ i)
      (support_develop_nonneg ha hb hc i x) (support_develop_nonneg ha hb hc i y)
  obtain ⟨z,rfl⟩ := k
  exact ⟨z,h₁,h₂⟩

theorem tile_split {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (x y : Hull) (t : ℝ) (ht : 0 ≤ t) (hle : t ≤ chordCost (tile a b c) x y) :
    ∃ z : Hull, chordCost (tile a b c) x z ≤ t ∧
      chordCost (tile a b c) z y ≤ chordCost (tile a b c) x y - t := by
  obtain ⟨z,h,k⟩ := tile_split_exact ha hb hc x y t ht hle
  exact ⟨z,h.le,k.le⟩

#print axioms tile_split_exact
#print axioms tile_split
end
end Klein.Hexagonal
