import MAction

/-! # Local homotopies for a reflected leg
A gate moves by a path on the surface. The corresponding sheet change
is recovered by lifting that path once. This makes consecutive legs
use exactly the same sheet, including at the final gate. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 38000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
  {a : Anchored D} {g c q : Mark.L} {rank : ℕ → ℕ} {B : Connector D c rank}

namespace Joint
open scoped unitInterval
variable {J : Frames a} {R : SurfaceMap a}

abbrev MovingPath (a : Anchored D) := letI := quotient a; C(I,C.Point)

structure Corner (R : SurfaceMap a) where
  point : Sky
  side : MovingPath a
  initial : side 0 = R (down a point)
  final : side 1 = down a point

structure SideLift (F : Realizes J R) (x : Corner R) where
  path : C(I,Sky)
  initial : path 0 = F.F x.point
  finalSheet : D.Γ
  final : path 1 = move J finalSheet x.point
  over : ∀ z, down a (path z) = x.side z

def sideLift (F : Realizes J R) (x : Corner R) : SideLift F x := by
  letI := quotient a
  have cov := deck_cover J
  have start : x.side 0 = down a (F.F x.point) := x.initial.trans (F.over x.point).symm
  let γ := cov.liftPath x.side (F.F x.point) start
  have h (z : I) : down a (γ z) = x.side z := congrFun (cov.liftPath_lifts _ _ start) z
  have atEnd := orbit J (u := x.point) (v := γ 1) ((h 1).trans x.final).symm
  exact ⟨γ,cov.liftPath_zero _ _ start,Classical.choose atEnd,
    (Classical.choose_spec atEnd).symm,h⟩

/-- Both open legs are given by their endpoints on the template. The
comparison between their projections is entirely on the quotient. -/
def Leg (J : Frames a) {R : SurfaceMap a} (x y : Corner R) (g k : D.Γ) : Prop :=
  letI := quotient a
  ∃ (γ δ : C(I,Sky)) (H : C(I × I,C.Point)),
    γ 0 = x.point ∧ γ 1 = move J g y.point ∧
    δ 0 = x.point ∧ δ 1 = move J k y.point ∧
    (∀ z, H (0,z) = R (down a (γ z))) ∧
    (∀ z, H (z,0) = x.side z) ∧ (∀ z, H (z,1) = y.side z) ∧
    (∀ z, H (1,z) = down a (δ z))

theorem Leg.transport {x y : Corner R} {g k : D.Γ} (h : Leg J x y g k)
    (F : Realizes J R) :
    F.ρ g * (sideLift F y).finalSheet = (sideLift F x).finalSheet * k := by
  letI := quotient a
  obtain ⟨γ,δ,H,e₀,e₁,d₀,d₁,b,lft,rgt,t⟩ := h
  let X := sideLift F x
  let Y := sideLift F y
  let A : C(I,Sky) := F.F.comp γ
  let B : C(I,Sky) := ⟨fun z => move J (F.ρ g) (Y.path z),
     (move_cont J _).comp Y.path.continuous⟩
  have l₀ : A 0 = X.path 0 := by
    change F.F (γ 0) = _
    rw [e₀,X.initial]
  have r₀ : A 1 = B 0 := by
    change F.F (γ 1) = move J (F.ρ g) (Y.path 0)
    rw [e₁,F.lift,Y.initial]
  have cov := deck_cover J
  obtain ⟨top,over,left,right⟩ := RelativeLift.square cov H A X.path B
    (fun z => (b z).trans (F.over _).symm) (fun z => (lft z).trans (X.over z).symm)
    (fun z => (rgt z).trans ((down_move J _ _).trans (Y.over z)).symm) l₀ r₀
  have start : top 0 = move J X.finalSheet (δ 0) := by rw [left,X.final,d₀]
  have eq : (top : I → Sky) = move J X.finalSheet ∘ δ := by
    apply cov.eq_of_comp_eq top.continuous ((move_cont J _).comp δ.continuous) _ 0 start
    exact funext (fun z => ((over z).trans (t z)).trans (down_move J _ _).symm)
  have last := congrFun eq 1
  rw [right,Function.comp_apply,d₁] at last
  change move J (F.ρ g) (Y.path 1) = _ at last
  rw [Y.final,←move_mul,←move_mul] at last
  exact deck_free J y.point last

#print axioms Leg.transport
end Joint
end
end Klein.Pants.Weave.Paving
