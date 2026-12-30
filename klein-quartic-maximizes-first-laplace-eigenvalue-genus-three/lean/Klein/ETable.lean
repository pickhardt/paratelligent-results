import CMGlue
import Mathlib.Tactic.FinCases

/-! A single face of the tetrahedron. Units are one midpoint step.
Each chord runs from the final end of cuff j towards the initial end
of cuff j+1. The displacements are measured from their shared seam.
-/
namespace Klein.Hexagonal.KleinMap
open Set Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

abbrev Code := Fin 4
def digit (k : Code) : ℤ := 2*k.val+1

structure Rod where
  level : Fin 3
  rev : Bool
  pos : Bool
namespace Rod
def start (r : Rod) := r.level.val + if r.rev then 1 else 0
def stop (r : Rod) := r.level.val + if r.rev then 0 else 1
def u (r : Rod) : ℤ := if r.pos then r.start else -(r.start:ℤ)
def v (r : Rod) : ℤ := if r.pos then -(r.stop:ℤ) else r.stop
def cents (r : Rod) : ℕ := if r.level.val = 2 then 155 else 118
end Rod

structure Triple where
  a : Rod
  b : Rod
  c : Rod

def fits (x y : Rod) (k : Code) : Prop := (4+x.v+y.u-digit k) % 8 = 0
instance (x y : Rod) (k : Code) : Decidable (fits x y k) := by unfold fits; infer_instance

def Works (z : Triple) (i j k : Code) :=
  fits z.a z.b i ∧ fits z.b z.c j ∧ fits z.c z.a k ∧
    z.a.cents + z.b.cents + z.c.cents ≤ 391
instance (z : Triple) (i j k : Code) : Decidable (Works z i j k) := by unfold Works; infer_instance

def RegularTriple (i j k : Code) :=
  i = j ∧ j = k ∧ (i = 0 ∨ i = 3)
instance (i j k : Code) : Decidable (RegularTriple i j k) := by unfold RegularTriple; infer_instance

/-- Entries for the two regular triples are ignored. -/
def witness : Code → Code → Code → Triple
  | 0, 0, 0 => ⟨⟨0,false,false⟩,⟨0,false,false⟩,⟨0,false,false⟩⟩
  | 0, 0, 1 => ⟨⟨0,false,true⟩,⟨2,false,false⟩,⟨1,true,true⟩⟩
  | 0, 0, 2 => ⟨⟨1,false,false⟩,⟨2,true,true⟩,⟨1,false,false⟩⟩
  | 0, 0, 3 => ⟨⟨1,false,true⟩,⟨0,true,false⟩,⟨2,true,false⟩⟩
  | 0, 1, 0 => ⟨⟨2,false,false⟩,⟨1,true,true⟩,⟨0,false,true⟩⟩
  | 0, 1, 1 => ⟨⟨1,false,false⟩,⟨2,true,true⟩,⟨0,true,true⟩⟩
  | 0, 1, 2 => ⟨⟨1,false,true⟩,⟨0,true,false⟩,⟨0,true,false⟩⟩
  | 0, 1, 3 => ⟨⟨1,false,true⟩,⟨0,true,false⟩,⟨1,false,false⟩⟩
  | 0, 2, 0 => ⟨⟨2,false,false⟩,⟨1,true,true⟩,⟨1,true,true⟩⟩
  | 0, 2, 1 => ⟨⟨0,false,true⟩,⟨1,true,false⟩,⟨0,false,true⟩⟩
  | 0, 2, 2 => ⟨⟨0,false,true⟩,⟨1,true,false⟩,⟨0,false,false⟩⟩
  | 0, 2, 3 => ⟨⟨1,true,true⟩,⟨1,true,false⟩,⟨0,false,false⟩⟩
  | 0, 3, 0 => ⟨⟨0,false,true⟩,⟨1,true,false⟩,⟨2,false,true⟩⟩
  | 0, 3, 1 => ⟨⟨0,false,true⟩,⟨1,true,false⟩,⟨1,true,true⟩⟩
  | 0, 3, 2 => ⟨⟨0,false,true⟩,⟨2,false,false⟩,⟨0,false,false⟩⟩
  | 0, 3, 3 => ⟨⟨1,true,true⟩,⟨2,false,false⟩,⟨0,false,false⟩⟩
  | 1, 0, 0 => ⟨⟨0,true,false⟩,⟨1,false,false⟩,⟨2,true,true⟩⟩
  | 1, 0, 1 => ⟨⟨0,false,false⟩,⟨2,false,false⟩,⟨1,true,true⟩⟩
  | 1, 0, 2 => ⟨⟨0,false,true⟩,⟨0,false,true⟩,⟨1,true,false⟩⟩
  | 1, 0, 3 => ⟨⟨0,false,true⟩,⟨0,false,true⟩,⟨2,false,false⟩⟩
  | 1, 1, 0 => ⟨⟨1,true,true⟩,⟨0,false,false⟩,⟨2,false,false⟩⟩
  | 1, 1, 1 => ⟨⟨0,false,true⟩,⟨0,false,true⟩,⟨0,false,true⟩⟩
  | 1, 1, 2 => ⟨⟨0,false,true⟩,⟨0,false,true⟩,⟨0,false,false⟩⟩
  | 1, 1, 3 => ⟨⟨0,true,true⟩,⟨0,true,false⟩,⟨1,false,false⟩⟩
  | 1, 2, 0 => ⟨⟨0,true,false⟩,⟨0,true,false⟩,⟨1,false,true⟩⟩
  | 1, 2, 1 => ⟨⟨0,false,true⟩,⟨0,false,false⟩,⟨0,false,true⟩⟩
  | 1, 2, 2 => ⟨⟨0,false,true⟩,⟨0,false,false⟩,⟨0,false,false⟩⟩
  | 1, 2, 3 => ⟨⟨1,true,true⟩,⟨0,false,false⟩,⟨0,false,false⟩⟩
  | 1, 3, 0 => ⟨⟨0,false,true⟩,⟨0,false,false⟩,⟨2,false,true⟩⟩
  | 1, 3, 1 => ⟨⟨0,false,true⟩,⟨0,false,false⟩,⟨1,true,true⟩⟩
  | 1, 3, 2 => ⟨⟨0,true,true⟩,⟨1,false,false⟩,⟨0,true,true⟩⟩
  | 1, 3, 3 => ⟨⟨1,false,true⟩,⟨1,false,true⟩,⟨2,true,false⟩⟩
  | 2, 0, 0 => ⟨⟨1,false,false⟩,⟨1,false,false⟩,⟨2,true,true⟩⟩
  | 2, 0, 1 => ⟨⟨0,true,false⟩,⟨1,false,true⟩,⟨0,true,false⟩⟩
  | 2, 0, 2 => ⟨⟨0,false,false⟩,⟨0,false,true⟩,⟨1,true,false⟩⟩
  | 2, 0, 3 => ⟨⟨0,false,false⟩,⟨0,false,true⟩,⟨2,false,false⟩⟩
  | 2, 1, 0 => ⟨⟨1,true,false⟩,⟨0,false,true⟩,⟨0,false,true⟩⟩
  | 2, 1, 1 => ⟨⟨0,false,false⟩,⟨0,false,true⟩,⟨0,false,true⟩⟩
  | 2, 1, 2 => ⟨⟨0,false,false⟩,⟨0,false,true⟩,⟨0,false,false⟩⟩
  | 2, 1, 3 => ⟨⟨0,true,true⟩,⟨0,true,true⟩,⟨1,false,false⟩⟩
  | 2, 2, 0 => ⟨⟨0,true,false⟩,⟨0,true,true⟩,⟨1,false,true⟩⟩
  | 2, 2, 1 => ⟨⟨0,false,false⟩,⟨0,false,false⟩,⟨0,false,true⟩⟩
  | 2, 2, 2 => ⟨⟨0,false,false⟩,⟨0,false,false⟩,⟨0,false,false⟩⟩
  | 2, 2, 3 => ⟨⟨1,true,false⟩,⟨0,false,true⟩,⟨2,false,true⟩⟩
  | 2, 3, 0 => ⟨⟨0,false,false⟩,⟨0,false,false⟩,⟨2,false,true⟩⟩
  | 2, 3, 1 => ⟨⟨0,false,false⟩,⟨0,false,false⟩,⟨1,true,true⟩⟩
  | 2, 3, 2 => ⟨⟨0,false,true⟩,⟨2,false,true⟩,⟨1,true,false⟩⟩
  | 2, 3, 3 => ⟨⟨0,true,true⟩,⟨1,false,true⟩,⟨2,true,false⟩⟩
  | 3, 0, 0 => ⟨⟨1,true,false⟩,⟨2,false,true⟩,⟨0,false,true⟩⟩
  | 3, 0, 1 => ⟨⟨0,false,false⟩,⟨2,false,true⟩,⟨0,false,true⟩⟩
  | 3, 0, 2 => ⟨⟨0,false,false⟩,⟨1,true,true⟩,⟨1,true,false⟩⟩
  | 3, 0, 3 => ⟨⟨0,false,false⟩,⟨1,true,true⟩,⟨2,false,false⟩⟩
  | 3, 1, 0 => ⟨⟨1,true,false⟩,⟨1,true,true⟩,⟨0,false,true⟩⟩
  | 3, 1, 1 => ⟨⟨0,false,false⟩,⟨1,true,true⟩,⟨0,false,true⟩⟩
  | 3, 1, 2 => ⟨⟨0,false,false⟩,⟨1,true,true⟩,⟨0,false,false⟩⟩
  | 3, 1, 3 => ⟨⟨2,false,true⟩,⟨1,true,false⟩,⟨1,true,false⟩⟩
  | 3, 2, 0 => ⟨⟨1,false,false⟩,⟨0,true,true⟩,⟨1,false,true⟩⟩
  | 3, 2, 1 => ⟨⟨1,false,false⟩,⟨0,true,true⟩,⟨0,true,true⟩⟩
  | 3, 2, 2 => ⟨⟨1,false,true⟩,⟨2,true,false⟩,⟨0,true,false⟩⟩
  | 3, 2, 3 => ⟨⟨2,false,true⟩,⟨1,true,false⟩,⟨0,false,false⟩⟩
  | 3, 3, 0 => ⟨⟨1,false,false⟩,⟨0,true,true⟩,⟨2,true,true⟩⟩
  | 3, 3, 1 => ⟨⟨1,false,true⟩,⟨2,true,false⟩,⟨1,false,true⟩⟩
  | 3, 3, 2 => ⟨⟨0,false,false⟩,⟨2,false,true⟩,⟨1,true,false⟩⟩
  | 3, 3, 3 => ⟨⟨0,false,false⟩,⟨0,false,false⟩,⟨0,false,false⟩⟩

set_option maxHeartbeats 12000000 in
theorem check_faces : ∀ i j k : Code, RegularTriple i j k ∨ Works (witness i j k) i j k := by
  decide +kernel

#print axioms check_faces
end
end Klein.Hexagonal.KleinMap
