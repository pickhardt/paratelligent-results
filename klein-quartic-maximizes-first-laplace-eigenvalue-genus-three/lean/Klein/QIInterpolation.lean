import QCAction

/-! The five parallel lines y = -t meet x = 1 of the Klein quartic in
three distinct real points each. Consequently a cubic vanishing at those
three points must be a scalar multiple of the restricted equation. -/
namespace Klein.Stability.Symmetry.Canonical
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 30000
namespace Pencil

def line (t z : ℂ) := z^3 - t^3*z - t

def good (t : ℂ) := ∃ r s u : ℂ, r ≠ s ∧ r ≠ u ∧ s ≠ u ∧
  line t r = 0 ∧ line t s = 0 ∧ line t u = 0

private theorem many (t : ℝ) (a : (-64:ℝ)^3 - t^3*(-64) - t < 0)
    (b : 0 < (-1:ℝ)^3 - t^3*(-1) - t) (c : 0 < t)
    (d : 0 < (64:ℝ)^3 - t^3*64 - t) : good t := by
  let f := fun z : ℝ => z^3 - t^3*z - t
  have H : Continuous f := by unfold f; fun_prop
  have e : f 0 < 0 := by simp [f,c]
  obtain ⟨r,hr,er⟩ := intermediate_value_Ioo (show (-64:ℝ) ≤ -1 by norm_num)
    H.continuousOn (show 0 ∈ Set.Ioo (f (-64)) (f (-1)) from ⟨a,b⟩)
  obtain ⟨s,hs,es⟩ := intermediate_value_Ioo' (show (-1:ℝ) ≤ 0 by norm_num)
    H.continuousOn (show 0 ∈ Set.Ioo (f 0) (f (-1)) from ⟨e,b⟩)
  obtain ⟨u,hu,eu⟩ := intermediate_value_Ioo (show (0:ℝ) ≤ 64 by norm_num)
    H.continuousOn (show 0 ∈ Set.Ioo (f 0) (f 64) from ⟨e,d⟩)
  have toLine (x : ℝ) (h : f x = 0) : line t x = 0 := by
    unfold line
    unfold f at h
    exact_mod_cast h
  have rs : r < s := hr.2.trans hs.1
  have su : s < u := hs.2.trans hu.1
  exact ⟨r,s,u,by exact_mod_cast rs.ne,by exact_mod_cast (rs.trans su).ne,
    by exact_mod_cast su.ne,toLine r er,toLine s es,toLine u eu⟩

def poly (a b c d e t : ℂ) := a + b*t + c*t^2 + d*t^3 + e*t^4

theorem interpolate {a b c d e : ℂ} (h : ∀ t, good t → poly a b c d e t = 0) :
    e = 0 ∧ ∀ t, poly a b c d e t = 0 := by
  have h2 := h 2 (by simpa using many 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have h3 := h 3 (by simpa using many 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have h4 := h 4 (by simpa using many 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have h5 := h 5 (by simpa using many 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have h6 := h 6 (by simpa using many 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  unfold poly at *
  have e0 : e = 0 := by linear_combination h2 / 24 - h3 / 6 + h4 / 4 - h5 / 6 + h6 / 24
  have d0 : d = 0 := by linear_combination -3 * h2 / 4 + 17 * h3 / 6 - 4 * h4 + 5 * h5 / 2 - 7 * h6 / 12
  have c0 : c = 0 := by linear_combination 119 * h2 / 24 - 52 * h3 / 3 + 91 * h4 / 4 - 40 * h5 / 3 + 71 * h6 / 24
  have b0 : b = 0 := by linear_combination -57 * h2 / 4 + 134 * h3 / 3 - 54 * h4 + 30 * h5 - 77 * h6 / 12
  have a0 : a = 0 := by linear_combination 15 * h2 - 40 * h3 + 45 * h4 - 24 * h5 + 5 * h6
  simp [a0,b0,c0,d0,e0]

theorem cubic {a b c d t : ℂ} (ht : good t)
    (h : ∀ z, line t z = 0 → poly a b c d 0 z = 0) :
    ∀ z, poly a b c d 0 z = d * line t z := by
  obtain ⟨r,s,u,rs,ru,su,hr,hs,hu⟩ := ht
  have subtr (x y : ℂ) (hx : line t x = 0) (hy : line t y = 0) (ne : x ≠ y) :
      b + d*t^3 + c*(x+y) = 0 := by
    have vx := h x hx
    have vy := h y hy
    refine (mul_eq_zero.mp (show (x-y)*(b+d*t^3+c*(x+y))=0 from ?_)).resolve_left
      (sub_ne_zero.mpr ne)
    unfold poly at vx vy
    unfold line at hx hy
    linear_combination vx - vy - d * hx + d * hy
  have m := subtr r s hr hs rs
  have n := subtr r u hr hu ru
  have ec : c = 0 := by
    refine (mul_eq_zero.mp (show c*(s-u) = 0 from ?_)).resolve_right (sub_ne_zero.mpr su)
    linear_combination m - n
  have w := h r hr
  intro z
  unfold line at hr ⊢
  unfold poly at w ⊢
  linear_combination w - d * hr + (z-r)*m + (z-r)*(z-s)*ec

#print axioms interpolate
#print axioms cubic
end Pencil
end
end Klein.Stability.Symmetry.Canonical
