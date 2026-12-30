import BWordAxis
import AComplete
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! Signed height above an oriented axis in Lorentz space. -/
namespace Klein.Pants.Weave.Paving
open Primitive Primitive.Lifted Darts Darts.Project Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 35000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
    {a : Anchored D} {i j k : ℕ} {J : Frames a} {g : D.Γ}

namespace Frames
variable (J)
def height (i : ℕ) : Space →ₗ[ℝ] ℝ where
  toFun p := det (C.tangent i 0) ((J.F (C.path i 0)).L.symm p).2
  map_add' p q := by simp [det]; ring
  map_smul' r p := by simp [det]; ring

theorem lift (i : ℕ) (r : ℝ) :
    a.coding.lifted i r = (J.F (C.path i 0)).L (ray r (C.tangent i 0)) := by
  rw [J.frame];rfl

theorem signed (i : ℕ) (p : Space) (t : ℝ) :
    det3 (a.coding.lifted i t) (a.coding.lifted i (1+t)) p =
      sinh 1 * J.height i p := by
  let F := J.F (C.path i 0)
  have e := F.volume (ray t (C.tangent i 0)) (ray (1+t) (C.tangent i 0)) (F.L.symm p)
  rw [F.L.apply_symm_apply] at e
  rw [J.lift,J.lift,e]
  change _ = _ * det (C.tangent i 0) (F.L.symm p).2
  simp only [det3,det,ray,sinh_add,cosh_add]
  linear_combination (sinh 1 * ((C.tangent i 0).1 * (F.L.symm p).2.2 -
    (C.tangent i 0).2 * (F.L.symm p).2.1)) * cosh_sq_sub_sinh_sq t

theorem Shift.preserve {J : Frames a} {d : ℝ} (u : J.Shift i g d) (p : Space) :
    J.height i ((J.T g).L p) = J.height i p := by
  apply mul_left_cancel₀ (sinh_pos_iff.mpr (show (0:ℝ)<1 by norm_num)).ne'
  rw [←J.signed i _ d,←J.signed i p 0,add_zero,←u 1,←zero_add d,←u 0,(J.T g).volume]

theorem level (i : ℕ) (y : ℝ) : ∃ (c : ℝ) (e : Space), 0<c ∧
    ∀ t, upper (c • a.coding.lifted i t + e) ∧ J.height i (c • a.coding.lifted i t + e) = y := by
  let v := C.tangent i 0
  let F := J.F (C.path i 0)
  let d := arsinh y
  let w : Space := (0,-y*v.2,y*v.1)
  refine ⟨cosh d,F.L w,cosh_pos _,fun t => ?_⟩
  rw [J.lift]
  change upper (cosh d • F.L (ray t v) + F.L w) ∧
    det v (F.L.symm (cosh d • F.L (ray t v) + F.L w)).2 = y
  rw [←map_smul,←map_add,F.time,F.L.symm_apply_apply]
  have h : Lifted.dot v v = 1 := C.speed i 0
  unfold Lifted.dot at h
  have r := cosh_sq_sub_sinh_sq d
  rw [show sinh d = y from sinh_arsinh y] at r
  refine ⟨⟨?_,?_⟩,?_⟩
  · simp [lor,Lifted.dot,w,ray]
    linear_combination (cosh d)^2 * cosh_sq_sub_sinh_sq t -
      ((cosh d * sinh t)^2 + y^2)*h + r
  · simpa [w,ray] using mul_pos (cosh_pos d) (cosh_pos t)
  · simp [det,w,ray]
    linear_combination y*h

theorem on_line (i : ℕ) {p : Space} (hp : upper p) (z : J.height i p = 0) :
    ∃ t, p = a.coding.lifted i t := by
  let v := C.tangent i 0
  let F := J.F (C.path i 0)
  let q := F.L.symm p
  have h : upper q := by rw [←F.time,F.L.apply_symm_apply];exact hp
  have r : Lifted.dot v v = 1 := C.speed i 0
  change det v q.2 = 0 at z
  have eq : xy q = xy Lifted.base + Lifted.dot v (xy q) • vel Lifted.base (0,v) := by
    have g : det v (xy q) = 0 := by
      unfold det xy
      rw [←mul_div_assoc,←mul_div_assoc,←sub_div]
      rw [show v.1*q.2.2-v.2*q.2.1 = 0 from z,zero_div]
    unfold Lifted.dot at r
    unfold det at g
    ext <;> simp [xy,Lifted.dot,vel,Lifted.base] at g ⊢
    · linear_combination -(q.2.1/q.1)*r - v.2*g
    · linear_combination -(q.2.2/q.1)*r + v.1*g
  obtain ⟨t,e⟩ := Project.complete baseOk h (by simp [lor,Lifted.dot,Lifted.base])
    (by simp [lor,r]) eq
  refine ⟨t,?_⟩
  rw [J.lift]
  apply F.L.symm.injective
  rw [F.L.symm_apply_apply]
  exact e.trans (by ext <;> simp [Project.flow,Project.span,ray,Lifted.base,v])

#print axioms on_line
end Frames
end
end Klein.Pants.Weave.Paving

