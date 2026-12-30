import ALifting
import AFrames

/-! # Recenter the lifted geodesic at any parameter
No transport rule for a side of a triangle is included in the input. -/
namespace Klein.Pants.Weave.Paving
open Primitive Primitive.Lifted Darts Darts.Project Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}

namespace Frames
variable {a : Anchored D} (J : Frames a)

theorem move (i : ℕ) (s t : ℝ) :
    (J.T (a.coding.sheet i s)).L
      ((J.F (C.path i s)).L (ray (t-s) (C.tangent i s))) =
    a.coding.lifted i t := by
  refine lift_unique C a.origin
    (p:=fun r => (J.T (a.coding.sheet i s)).L
      ((J.F (C.path i s)).L (ray (r-s) (C.tangent i s)))) (q:=a.coding.lifted i)
    ?_ ?_ ?_ (a.coding.plane i) ?_ (s:=s) ?_ t
  · apply (J.T _).L.continuous.comp
    apply (J.F _).L.continuous.comp
    unfold ray
    fun_prop
  · change Continuous (fun r => a.frame (C.path i 0) (ray r (C.tangent i 0)))
    simp_rw [← J.frame]
    apply (J.F _).L.continuous.comp
    unfold ray
    fun_prop
  · intro r
    rw [(J.T _).time,(J.F _).time]
    exact Lifted.valid (C.speed i s) _
  · intro r
    have ok := Lifted.valid (C.speed i s) (r-s)
    rw [J.over _ _ (((J.F _).time _).mpr ok),J.down _ _ ok,C.exponential,add_sub_cancel]
    exact (a.coding.over i r).symm
  · dsimp only
    rw [sub_self,show ray 0 (C.tangent i s) = Lifted.base by simp [ray,Lifted.base],
      J.act,J.frame]
    exact a.coding.atPoint i s

theorem travel (x : C.Point) (g : D.Γ) (i : ℕ) (s t : ℝ) :
    J.change x (g*((a.coding.sheet i s)⁻¹ * a.coding.sheet i t)) (C.path i t) Lifted.base =
      Project.flow (J.change x g (C.path i s) Lifted.base)
        (J.change x g (C.path i s) (0,C.tangent i s)) (t-s) := by
  have ray_eq : ray (t-s) (C.tangent i s) = Project.flow Lifted.base (0,C.tangent i s) (t-s) := by
    ext <;> simp [ray,Project.flow,Project.span,Lifted.base]
  rw [show Project.flow (J.change x g (C.path i s) Lifted.base)
        (J.change x g (C.path i s) (0,C.tangent i s)) (t-s) =
      J.change x g (C.path i s) (ray (t-s) (C.tangent i s)) by
        rw [ray_eq];simp only [Project.flow,Project.span,map_add,map_smul]]
  apply (J.F x).L.injective
  have eqt : (J.T (a.coding.sheet i t)).L ((J.F (C.path i t)).L Lifted.base) =
      a.coding.lifted i t := by rw [J.act,J.frame];exact a.coding.atPoint i t
  rw [J.eq,J.eq,J.mul,J.mul,eqt,←J.move i s t,←J.mul,←J.mul,mul_assoc,inv_mul_cancel,mul_one]

def development : Darts.Development a.sheets where
  pos x g y := J.change x g y Lifted.base
  vec x g y u := J.change x g y (0,u)
  above := J.positive
  project x g y := by
    rw [← J.down _ _ (J.positive x g y),J.eq,J.over _ _ (((J.F y).time _).mpr baseOk),
      J.down _ _ baseOk,a.center]
  origin x := J.self x _
  frame x v := J.self x _
  normal x g y v := by rw [J.isometry];simp [lor,Lifted.dot,Lifted.base]
  norm x g y v hv := by rw [J.isometry];simp [lor,show Lifted.dot v v = 1 from hv]
  volume x g y u v := by rw [J.oriented];simp [det3,Lifted.base]
  travel := J.travel

#print axioms development
end Frames
end
end Klein.Pants.Weave.Paving
