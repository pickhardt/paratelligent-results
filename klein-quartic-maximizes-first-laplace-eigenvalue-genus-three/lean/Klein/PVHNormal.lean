import MCRibbon
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! Normal coordinates of a transverse geodesic. The signed distance
from the cuff is the independent variable. The two offsets below give
time along the crossing geodesic and arclength along the cuff. -/
namespace Klein.Primitive.Lifted.Collar
open Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

def normal (v : V) : V := (-v.2,v.1)

theorem normalUnit {v : V} (hv : unit v) : unit (normal v) := by
  unfold unit dot at *
  simp [normal,add_comm,hv]

def time (v u : V) (d : ℝ) := arsinh (sinh d / det v u)
def along (v u : V) (d : ℝ) := arsinh (sinh (time v u d) * dot v u / cosh d)

theorem continuous_time (v u : V) : Continuous (time v u) := by
  unfold time
  exact continuous_arsinh.comp (continuous_sinh.div_const _)

theorem continuous_along (v u : V) : Continuous (along v u) := by
  unfold along
  exact continuous_arsinh.comp
    (((continuous_sinh.comp (continuous_time v u)).mul continuous_const).div
      continuous_cosh (fun x => (cosh_pos x).ne'))

theorem transverse {v u : V} (h : det v u ≠ 0) (d : ℝ) :
    sinh (time v u d) * det v u = sinh d := by
  rw [time,sinh_arsinh,div_mul_cancel₀ _ h]

theorem tangent (v u : V) (d : ℝ) :
    cosh d * sinh (along v u d) = sinh (time v u d) * dot v u := by
  rw [along,sinh_arsinh,mul_div_cancel₀ _ (cosh_pos d).ne']

theorem pythagoras {v u : V} (hv : unit v) (hu : unit u) :
    dot v u ^ 2 + det v u ^ 2 = 1 := by
  calc
    _ = dot v v * dot u u := by unfold dot det;ring
    _ = 1 := by rw [show dot v v = 1 from hv,show dot u u = 1 from hu,one_mul]

theorem longitudinal {v u : V} (hv : unit v) (hu : unit u)
    (h : det v u ≠ 0) (d : ℝ) :
    cosh (time v u d) = cosh d * cosh (along v u d) := by
  have e : (cosh d * cosh (along v u d))^2 =
      1 + sinh d ^ 2 + (cosh d * sinh (along v u d))^2 := by
    linear_combination cosh d ^ 2 * cosh_sq_sub_sinh_sq (along v u d) +
      cosh_sq_sub_sinh_sq d
  rw [tangent,←transverse h d] at e
  have r : cosh (time v u d)^2 = (cosh d * cosh (along v u d))^2 := by
    rw [e]
    linear_combination cosh_sq_sub_sinh_sq (time v u d) -
      sinh (time v u d)^2 * pythagoras hv hu
  nlinarith only [r,cosh_pos (time v u d),mul_pos (cosh_pos d) (cosh_pos (along v u d))]

theorem coordinates {v u : V} (hv : unit v) (hu : unit u)
    (h : det v u ≠ 0) (d : ℝ) :
    ray (time v u d) u =
      cosh d • ray (along v u d) v + sinh d • ((0,normal v) : Space) := by
  have hx : dot v u * v.1 + det v u * (-v.2) = u.1 := by
    unfold unit dot at hv
    unfold dot det
    linear_combination u.1 * hv
  have hy : dot v u * v.2 + det v u * v.1 = u.2 := by
    unfold unit dot at hv
    unfold dot det
    linear_combination u.2 * hv
  ext <;> simp only [ray,normal,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
    Prod.smul_snd,smul_eq_mul,mul_zero,add_zero]
  · exact longitudinal hv hu h d
  · rw [←mul_assoc,tangent,←transverse h d]
    linear_combination -sinh (time v u d) * hx
  · rw [←mul_assoc,tangent,←transverse h d]
    linear_combination -sinh (time v u d) * hy

#print axioms coordinates
end
end Klein.Primitive.Lifted.Collar
