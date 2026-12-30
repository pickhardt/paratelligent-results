import CMCompact
import CMTurns
import CSFirst
import CKReference

/-! Isometry classes within one explicit marked family. All isometries of
the resulting metric spaces are allowed, including changes of decomposition. -/
namespace Klein.Hexagonal
open Pants
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 40000

def same : Setoid Marking where
  r p q := Nonempty (Glued p ≃ᵢ Glued q)
  iseqv := ⟨fun _ => ⟨IsometryEquiv.refl _⟩,
    fun ⟨e⟩ => ⟨e.symm⟩,fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

def Moduli := Quotient same
def forget (p : Marking) : Moduli := Quotient.mk same p
def basepoint : Moduli := forget reference

theorem isometric (p q : Marking) :
    forget p = forget q ↔ Nonempty (Glued p ≃ᵢ Glued q) :=
  ⟨fun h => Quotient.exact (s:=same) (a:=p) (b:=q) h,fun h => Quotient.sound (s:=same) (a:=p) (b:=q) h⟩

theorem onto : Function.Surjective forget := by
  intro x
  refine Quotient.inductionOn x ?_
  exact fun p => ⟨p,rfl⟩

def objective : Moduli → ℝ :=
  Quotient.lift (fun p => first (Glued p)) (fun _ _ h => first_eq (Classical.choice h))

theorem objective_def (p : Marking) : objective (forget p) = first (Glued p) := rfl

def coordinates : FenchelNielsen Marking where
  coord := Subtype.val
  marked := Subtype.val_injective
  range := Subtype.range_val

theorem periodic : TwistLaw coordinates forget := by
  intro p q k _ eq
  exact ((isometric p q).mpr ⟨turn k eq⟩).symm

theorem reflected (p q : Marking) (h : q.val = Weave.Reverse.coords p.val) :
    forget q = forget p :=
  ((isometric p q).mpr ⟨mirror h⟩).symm

theorem lift_periods (p : Marking) (n : ℕ → ℤ) :
    ∃ q : Marking, q.val = adjust p.val n ∧ Nonempty (Glued q ≃ᵢ Glued p) := by
  obtain ⟨q,h,e⟩ := periodic.lift p n
  exact ⟨q,h,(isometric q p).mp e⟩

theorem regular_class {p : Marking} {L : ℝ} (r : Regular L p.val) :
    forget p = basepoint := congrArg forget (Subtype.ext (unique r).2)

#print axioms periodic
#print axioms reflected
#print axioms objective
#print axioms regular_class
end
end Klein.Hexagonal
