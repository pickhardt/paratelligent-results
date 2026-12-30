import CXCrossing

/-! # Closing the sixth side of the hexagon
The endpoint computed from the second cuff is the same point as the
endpoint reached by going backwards along the third cuff. The same
statement in the reflected frame identifies the other endpoint.
-/
namespace Klein.Hexagonal
open Real UnitVector
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 28000

variable {a b c : ℝ}
theorem seam_equation (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    cosh (crossing a b c) * (sinh a * sinh b) = cosh a * cosh b + cosh c :=
  (eq_div_iff (mul_pos (sinh_pos_iff.mpr ha) (sinh_pos_iff.mpr hb)).ne').mp
    (cosh_crossing ha hb c)

theorem lateral (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    sinh (crossing a b c) * (cosh b * cosh (crossing b c a)) -
      cosh (crossing a b c) * sinh (crossing b c a) =
    sinh (crossing a c b) * cosh c := by
  have k : cosh b * cosh (crossing b c a) * sinh c - cosh (crossing a b c) * sinh a =
      sinh b * cosh c := by
    apply mul_left_cancel₀ (sinh_pos_iff.mpr hb).ne'
    linear_combination cosh b * seam_equation hb hc a - seam_equation ha hb c +
      cosh c * cosh_sq_sub_sinh_sq b
  have f := crossing_sine hb ha hc
  rw [crossing_swap b a] at f
  apply mul_left_cancel₀ (sinh_pos_iff.mpr hc).ne'
  linear_combination sinh (crossing a b c) * k + cosh (crossing a b c) * f +
    cosh c * crossing_sine ha hb hc

theorem vertical (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    sinh b * cosh (crossing b c a) = sinh a * (cosh (crossing a c b) * cosh c) -
      cosh a * sinh c := by
  apply mul_left_cancel₀ (sinh_pos_iff.mpr hc).ne'
  linear_combination seam_equation hb hc a - cosh c * seam_equation ha hc b -
    cosh a * cosh_sq_sub_sinh_sq c

theorem equal_xy {p q : UnitVector} (x : p.x = q.x) (y : p.y = q.y) : p = q := by
  have k := p.norm
  rw [x,y] at k
  have t : p.time = q.time := by
    apply mul_left_cancel₀ (add_pos p.positive q.positive).ne'
    linear_combination k - q.norm
  cases p
  cases q
  simp only at x y t
  congr

theorem endpoint (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    east (crossing a b c) (north b (east (-crossing b c a) base)) =
      north a (east (crossing a c b) (north (-c) base)) := by
  apply equal_xy <;> simp [east,north,swap,base]
  · linear_combination lateral ha hb hc
  · linear_combination vertical ha hb hc

def reflectAxis (p : UnitVector) : UnitVector :=
  ⟨p.time,-p.x,p.y,p.positive,by simpa only [neg_sq] using p.norm⟩

theorem mirror_east (s : ℝ) (p : UnitVector) :
    reflectAxis (east s p) = east (-s) (reflectAxis p) := by
  apply equal_xy <;> simp [reflectAxis,east]
  ring

theorem mirror_north (s : ℝ) (p : UnitVector) :
    reflectAxis (north s p) = north s (reflectAxis p) := by
  apply equal_xy <;> simp [reflectAxis,east,north,swap]

theorem east_cancel (s : ℝ) (p : UnitVector) : east s (east (-s) p) = p := by
  apply equal_xy <;> simp [east]
  linear_combination p.x * cosh_sq_sub_sinh_sq s

theorem endpoint' (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    north a (east (crossing a c b) base) =
      east (crossing a b c) (north b (east (-crossing b c a) (north (-c) base))) := by
  have e := congrArg (fun p => east (crossing a b c) (reflectAxis p)) (endpoint hb ha hc)
  dsimp only at e
  have h : reflectAxis base = base := by apply equal_xy <;> simp [reflectAxis,base]
  rw [crossing_swap b a,mirror_east,east_cancel,mirror_north,mirror_east,neg_neg,h,
    mirror_north,mirror_east,mirror_north,h] at e
  exact e

#print axioms endpoint
#print axioms endpoint'
end
end Klein.Hexagonal
