import DOrthogonal
import CXRim

/-! # Oriented coordinates along a cuff

Each cuff is sent to the positive horizontal axis. Its own support
becomes the vertical coordinate. The neighboring supports become the
signed distances in the ambient Lorentz coordinates from its end planes.
-/

namespace Klein.Hexagonal
open Real UnitVector Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2900000

def shiftEast (s : ℝ) : UnitVector ≃ᵢ UnitVector where
  toFun := east s
  invFun := east (-s)
  left_inv p := by simpa only [neg_neg] using east_cancel (-s) p
  right_inv p := east_cancel s p
  isometry_toFun := Isometry.of_dist_eq fun p q => by
    rw [plane_dist,plane_dist,pair_east]

def exchangeAxes : UnitVector ≃ᵢ UnitVector where
  toFun := swap
  invFun := swap
  left_inv p := rfl
  right_inv p := rfl
  isometry_toFun := Isometry.of_dist_eq fun p q => by
    rw [plane_dist,plane_dist]
    congr 1
    simp only [pair,swap]
    ring

def flipX : UnitVector ≃ᵢ UnitVector where
  toFun := reflectAxis
  invFun := reflectAxis
  left_inv p := by apply vector_ext <;> simp [reflectAxis]
  right_inv p := by apply vector_ext <;> simp [reflectAxis]
  isometry_toFun := Isometry.of_dist_eq fun p q => by
    simp [plane_dist,pair,reflectAxis]

def shiftNorth (s : ℝ) : UnitVector ≃ᵢ UnitVector :=
  (exchangeAxes.trans (shiftEast s)).trans exchangeAxes

def cuffFrame (a b c : ℝ) : Fin 3 → (UnitVector ≃ᵢ UnitVector) :=
  let turn := flipX.trans exchangeAxes
  ![(exchangeAxes.trans flipX).trans (shiftEast a),
    (shiftEast (-crossing a b c)).trans turn,
    (((shiftNorth (-a)).trans (shiftEast (-crossing a c b))).trans turn).trans (shiftEast c)]

theorem cuff_frame_y (a b c : ℝ) (j : Fin 3) (p : UnitVector) :
    (cuffFrame a b c j p).y = support a b c (2 * (j.val : Fin 6)) p := by
  fin_cases j
  · rfl
  · change (reflectAxis (east (-crossing a b c) p)).x = west (crossing a b c) p
    simp [reflectAxis,east,west]
    ring
  · change (reflectAxis (east (-crossing a c b) (north (-a) p))).x =
      topLeft a (crossing a c b) p
    simp [reflectAxis,east,north,swap,topLeft]
    ring

theorem cuff_frame_end (a b c : ℝ) (j : Fin 3) (p : UnitVector) :
    west (![a,b,c] j) (cuffFrame a b c j p) =
      support a b c (2 * (j.val : Fin 6) + 1) p := by
  fin_cases j
  · change west a (east a (reflectAxis p.swap)) = p.y
    rw [west_east]
    simp [swap,reflectAxis]
  · let d := crossing a b c
    change west b (reflectAxis (east (-d) p)).swap = sinh b * entry d p - cosh b * p.y
    simp only [swap,reflectAxis,east,west,entry,Real.sinh_neg,Real.cosh_neg]
    ring
  · let e := crossing a c b
    change west c (east c (reflectAxis (east (-e) (north (-a) p))).swap) = above a p
    rw [west_east]
    simp [swap,reflectAxis,east,north,above]
    ring

variable {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
include ha hb hc

theorem cuff_frame_x (j : Fin 3) (p : UnitVector) :
    (cuffFrame a b c j p).x = support a b c (2 * (j.val : Fin 6) - 1) p := by
  fin_cases j
  · change (east a (reflectAxis p.swap)).x = above a p
    simp [swap,reflectAxis,east,above]
    ring
  · rfl
  · let d := crossing a b c
    let e := crossing a c b
    change (east c (reflectAxis (east (-e) (north (-a) p))).swap).x =
      sinh b * entry d p - cosh b * p.y
    have coef : sinh c * cosh e * cosh a - cosh c * sinh a = sinh b * cosh d := by
      apply mul_right_cancel₀ (sinh_pos_iff.mpr ha).ne'
      unfold d e
      linear_combination cosh a * seam_equation ha hc b - seam_equation ha hb c +
        cosh c * cosh_sq_sub_sinh_sq a
    simp [swap,reflectAxis,east,north,entry]
    unfold d e at *
    linear_combination p.time * coef - p.y * seam_equation ha hc b +
      p.x * crossing_sine ha hb hc

#print axioms cuff_frame_x
#print axioms cuff_frame_y
#print axioms cuff_frame_end
end
end Klein.Hexagonal
