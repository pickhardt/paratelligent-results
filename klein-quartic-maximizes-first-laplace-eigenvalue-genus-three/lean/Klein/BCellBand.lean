import BCellMesh

/-! # The cellular count for disks, bands and caps
Use a disk for each junction and a rectangular band for each
edge. On the disk boundaries the attachment intervals alternate
with the free intervals. Every rectangle contributes two more
free sides. Capping a circle adds one face. -/
namespace Klein.Primitive.Lifted.Darts
open Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 34000

structure FaceCount where
  v : ℕ
  e : ℕ
  f : ℕ

namespace FaceCount
def chi (c : FaceCount) : ℤ := c.v - (c.e : ℤ) + c.f

inductive Refines : FaceCount → FaceCount → Prop
  | exact (a : FaceCount) : Refines a a
  | splitEdge {a b : FaceCount} : Refines a b →
      Refines a ⟨b.v+1,b.e+1,b.f⟩
  | splitDisk {a b : FaceCount} : Refines a b →
      Refines a ⟨b.v,b.e+1,b.f+1⟩

theorem Refines.same {a b : FaceCount} (h : Refines a b) : a.chi = b.chi := by
  induction h with
  | exact => rfl
  | splitEdge _ ih => rw [ih]; simp only [chi,Nat.cast_add,Nat.cast_one]; ring
  | splitDisk _ ih => rw [ih]; simp only [chi,Nat.cast_add,Nat.cast_one]; ring

def bands (j r c : ℕ) : FaceCount :=
  let feet := 2*r
  ⟨2*feet, feet + feet + 2*r, j+r+c⟩

def samplesIn {X : Type} (m : Mesh X) (A : Set X) : FaceCount :=
  ⟨(samples m.vertices A).card,(samples m.edges A).card,(samples m.faces A).card⟩

theorem evaluate {X : Type} (m : Mesh X) (A : Set X) (j r c : ℕ)
    (h : Refines (bands j r c) (samplesIn m A)) :
    m.chi A = j - (r : ℤ) + c := by
  change (samplesIn m A).chi = _
  rw [← h.same]
  simp only [bands,chi,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  ring

#print axioms evaluate
end FaceCount
end
end Klein.Primitive.Lifted.Darts
