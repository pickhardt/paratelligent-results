import ADrawCover
import AAtlas

/-! # One anchored covering plane for the three constructions -/
namespace Klein.Pants.Weave.Paving
open Primitive Primitive.Lifted Darts Darts.Project Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}

structure Motion where
  L : Space ≃L[ℝ] Space
  time : ∀ p, upper (L p) ↔ upper p
  inner : ∀ p q, lor (L p) (L q) = lor p q
  volume : ∀ p q r, det3 (L p) (L q) (L r) = det3 p q r

structure Frames (a : Anchored D) where
  F : C.Point → Motion
  T : D.Γ → Motion
  frame : ∀ x p, (F x).L p = a.frame x p
  act : ∀ g p, (T g).L p = C.act a.origin (a.identify g) p
  over : ∀ g p, upper p → C.proj a.origin ((T g).L p) = C.proj a.origin p

def Anchored.sheets (a : Anchored D) : Sheets C where
  G := D.Γ
  hom := D.H
  f := a.coding.sheet
  mon := D.axis
  periodic := a.coding.period
  read := D.axial

namespace Frames
variable {a : Anchored D} (J : Frames a)

theorem mul (g h : D.Γ) (p : Space) :
    (J.T (g*h)).L p = (J.T g).L ((J.T h).L p) := by
  simp only [J.act,a.compose]

theorem one (p : Space) : (J.T 1).L p = p := by rw [J.act,a.identity]

theorem down (x : C.Point) (p : Space) (h : upper p) :
    C.proj a.origin ((J.F x).L p) = C.proj x p := by rw [J.frame,a.project _ _ h]

def change (x : C.Point) (g : D.Γ) (y : C.Point) : Space ≃L[ℝ] Space :=
  (((J.F y).L.trans (J.T g).L).trans (J.F x).L.symm)

theorem eq (x : C.Point) (g : D.Γ) (y : C.Point) (p : Space) :
    (J.F x).L (J.change x g y p) = (J.T g).L ((J.F y).L p) :=
  (J.F x).L.apply_symm_apply _

theorem positive (x : C.Point) (g : D.Γ) (y : C.Point) : upper (J.change x g y Lifted.base) := by
  rw [← (J.F x).time,J.eq,(J.T g).time,(J.F y).time]
  exact baseOk

theorem isometry (x : C.Point) (g : D.Γ) (y : C.Point) (p q : Space) :
    lor (J.change x g y p) (J.change x g y q) = lor p q := by
  rw [← (J.F x).inner,J.eq,J.eq,(J.T g).inner,(J.F y).inner]

theorem oriented (x : C.Point) (g : D.Γ) (y : C.Point) (p q r : Space) :
    det3 (J.change x g y p) (J.change x g y q) (J.change x g y r) = det3 p q r := by
  rw [← (J.F x).volume,J.eq,J.eq,J.eq,(J.T g).volume,(J.F y).volume]

theorem self (x : C.Point) (p : Space) : J.change x 1 x p = p := by
  apply (J.F x).L.injective
  rw [J.eq,J.one]

#print axioms Anchored.sheets
end Frames
end
end Klein.Pants.Weave.Paving
