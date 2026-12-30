import LCGeometry

/-! # The local permutation from the actual signed tangents -/
namespace Klein.Primitive.Lifted
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 25000

namespace Darts
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

def reverseDir (u : V) (b : Bool) := if b then -u else u

structure Cross where
  enter : V
  leave : V
  first : unit enter
  second : unit leave
  nonparallel : det enter leave ≠ 0

namespace Cross
variable (p : Cross)
def neg := decide (det p.enter p.leave < 0)
def signed (x y : Bool) := det (reverseDir p.enter x) (reverseDir p.leave y)
def turn (x y : Bool) := arccos (dot (reverseDir p.enter x) (reverseDir p.leave y))

theorem handed (x y : Bool) : decide (p.signed x y < 0) = (x ^^ y ^^ p.neg) := by
  have ne := p.nonparallel
  unfold det at ne
  cases x <;> cases y <;> simp [signed,neg,reverseDir,det] <;>
    apply Bool.eq_iff_iff.mpr <;> simp <;> constructor <;> intro h <;> rcases lt_or_gt_of_ne ne with hn|hn <;> linarith

theorem opposite (x y : Bool) : p.turn x (!y) = π - p.turn x y := by
  have h : reverseDir p.leave (!y) = -reverseDir p.leave y := by
    cases y <;> simp [reverseDir]
  rw [turn,h,show dot (reverseDir p.enter x) (-reverseDir p.leave y) =
    -dot (reverseDir p.enter x) (reverseDir p.leave y) by simp [dot];ring, Real.arccos_neg]
  rfl

theorem alternate (x y : Bool) : p.turn (!x) (!y) = p.turn x y := by
  cases x <;> cases y <;> simp [turn,dot,reverseDir]

theorem independent (x y z : Bool) : p.turn (z ^^ x) (z ^^ y) = p.turn x y := by
  cases z
  · simp
  · simpa using p.alternate x y

theorem bounds (x y : Bool) : 0 ≤ p.turn x y ∧ p.turn x y ≤ π :=
  ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
end Cross

namespace Marks
variable (m : Marks a i j k)

def IJ : Cross :=
  let h := a.center m.base
  ⟨_,_,a.speed i (a.cross i j).1,a.speed j (a.cross i j).2,
    a.transverse i j h.1 _ _ h.2.2.2⟩
def JK : Cross :=
  let h := a.center m.apex
  ⟨_,_,a.speed j (a.cross k j).2,a.speed k (a.cross k j).1,
    a.transverse j k (Ne.symm h.1) _ _ h.2.2.2.symm⟩
def KI : Cross :=
  let h := a.center m.side
  ⟨_,_,a.speed k (a.cross k i).1,a.speed i (a.cross k i).2,
    a.transverse k i h.1 _ _ h.2.2.2⟩

def crossing (t : Fin 3) : Cross := if t=0 then m.IJ else if t=1 then m.JK else m.KI
def raw : Code := (m.IJ.neg,m.JK.neg,m.KI.neg)

theorem signAt (t : Fin 3) : (m.crossing t).neg = e m.raw t := by
  fin_cases t <;> rfl
end Marks

#print axioms Cross.handed
#print axioms Marks.signAt

end Darts
end
end Klein.Primitive.Lifted
