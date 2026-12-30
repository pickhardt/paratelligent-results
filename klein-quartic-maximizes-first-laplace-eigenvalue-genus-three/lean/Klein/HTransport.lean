import PVHNormal
import ARecenter

/-! A change of centered frame along a cuff carries its unit left
normal to the same ambient vector. This follows from the signed volume
form and the change of origin on the lifted geodesic. -/
namespace Klein.Pants.Weave.Paving.Frames
open Primitive Primitive.Lifted Primitive.Lifted.Collar Darts.Project Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

theorem rayArea (v : V) (z : Space) (s : ℝ) :
    det3 (ray s v) (ray (s+1) v) z = -sinh 1 * lor (0,normal v) z := by
  simp only [det3,ray,det,normal,lor,Lifted.dot,cosh_add,sinh_add]
  linear_combination sinh 1 * (v.1*z.2.2-v.2*z.2.1) * cosh_sq_sub_sinh_sq s

theorem carryNormal (M : Space ≃L[ℝ] Space) (v w : V) (h : ℝ)
    (metric : ∀ x y, lor (M x) (M y) = lor x y)
    (orientation : ∀ x y z, det3 (M x) (M y) (M z) = det3 x y z)
    (line : ∀ t : ℝ, M (ray t w) = ray (h+t) v) :
    M (0,normal w) = (0,normal v) := by
  have e (z : Space) : lor (M (0,normal w)) z = lor (0,normal v) z := by
    obtain ⟨y,rfl⟩ := M.surjective z
    rw [metric]
    apply mul_left_cancel₀ (neg_ne_zero.mpr (sinh_ne_zero.mpr one_ne_zero) : -sinh 1 ≠ 0)
    rw [←rayArea w y 0,←rayArea v (M y) h,←orientation,line,line,add_zero,zero_add]
  have x := e (1,0,0)
  have y := e (0,1,0)
  have z := e (0,0,1)
  simp [lor,Lifted.dot] at x y z
  exact Prod.ext x (Prod.ext y z)

variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
  {a : Anchored D} (J : Frames a)

theorem unchanged (x : C.Point) (g : D.Γ) (y : C.Point) {p : Space} (hp : upper p) :
    C.proj x (J.change x g y p) = C.proj y p := by
  have ok : upper (J.change x g y p) := by
    rw [←(J.F x).time,J.eq,(J.T g).time,(J.F y).time]
    exact hp
  rw [←J.down _ _ ok,J.eq,J.over _ _ (((J.F y).time _).mpr hp),J.down _ _ hp]

def shift (i : ℕ) (s h : ℝ) :=
  J.change (C.path i s) ((a.coding.sheet i s)⁻¹ * a.coding.sheet i (s+h)) (C.path i (s+h))

theorem shiftRay (i : ℕ) (s h t : ℝ) :
    J.shift i s h (ray t (C.tangent i (s+h))) = ray (h+t) (C.tangent i s) := by
  apply (J.F (C.path i s)).L.injective
  apply (J.T (a.coding.sheet i s)).L.injective
  rw [shift,J.eq,←J.mul,mul_inv_cancel_left]
  have l' := J.move i (s+h) (s+h+t)
  have r' := J.move i s (s+h+t)
  rw [add_sub_cancel_left] at l'
  rw [add_assoc,add_sub_cancel_left,←add_assoc] at r'
  exact l'.trans r'.symm

theorem shiftNormal (i : ℕ) (s h : ℝ) :
    J.shift i s h (0,normal (C.tangent i (s+h))) = (0,normal (C.tangent i s)) :=
  carryNormal _ _ _ h (J.isometry _ _ _) (J.oriented _ _ _) (J.shiftRay i s h)

include J in
theorem crossRay (i : ℕ) (s : ℝ) (u : V) (hu : Lifted.unit u)
    (h : det (C.tangent i s) u ≠ 0) (d : ℝ) :
    let v := C.tangent i s
    let y := s + along v u d
    C.proj (C.path i s) (ray (time v u d) u) =
      C.proj (C.path i y) (ray d (normal (C.tangent i y))) := by
  intro v y
  have r : J.shift i s (along v u d) (ray d (normal (C.tangent i y))) =
      ray (time v u d) u := by
    have k (w : V) : ray d (normal w) =
        cosh d • ray 0 w + sinh d • ((0,normal w) : Space) := by
      ext <;> simp [ray]
    unfold y
    rw [k,map_add,map_smul,map_smul,J.shiftRay,J.shiftNormal,add_zero]
    exact (coordinates (C.speed i s) hu h d).symm
  rw [←r]
  exact J.unchanged _ _ _ (Lifted.valid (normalUnit (C.speed i y)) d)

#print axioms carryNormal
#print axioms crossRay
end
end Klein.Pants.Weave.Paving.Frames
