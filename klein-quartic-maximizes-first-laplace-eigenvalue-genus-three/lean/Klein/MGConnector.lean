import MGSuffix

/-! # One annular connector followed by one perpendicular

Close each open segment to the base point by stems. Intersection
with a test cuff consists of the one crossing of the annulus plus
the two oppositely oriented stems. Summing cancels the stems. -/
namespace Klein.Pants.Weave
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

namespace Paving
open Strip
variable {l : ℕ → ℝ} {a : Surface l} {rank : ℕ → ℕ}
  {d : Deck a} {c g q : Mark.L} {x : Point}


structure Connector (d : Deck a) (c : Mark.L) (rank : ℕ → ℕ) where
  dir : ℕ → ℤ
  sign : ∀ p ∈ c, Mark.Sign (dir p)
  arm : ℕ → ℕ → d.Γ
  arc : ℕ → ℕ → d.Γ
  seam : ℕ → ℕ → d.Γ

namespace Connector
variable (B : Connector d c rank)

def segment (j p : ℕ) := B.arc j p * B.seam j p
def start (j : ℕ) := route (B.segment j) (slots c j)
def stem (j p : ℕ) :=
  (route (B.segment j) (back (slots c j) p))⁻¹ * B.arm j p
def side (p : ℕ) := B.dir p • a.v (rank p)
def collar (j p : ℕ) :=
  (B.arm j p * d.axis (rank p) ^ B.dir p * (B.arm j p)⁻¹) ^ (-flow c j p)
def segmentAt (j : ℕ) (n : Lift) (p : ℕ) := B.collar j p ^ n p * B.segment j p

structure Stems (B : Connector d c rank) where
  pos : ℕ → ℕ → Mark.L → ℤ
  returnTo : ∀ j < 7, ∀ t ∈ c, pos j t (slots c j) = pos j t []
  cross : ∀ j < 7, ∀ t ∈ c, Steps (slots c j) (fun p r =>
    form (d.ab (B.segment j p)) (B.side t) =
      pos j t (p::r) - pos j t r + (if p = t then flow c j p else 0))

namespace Stems
variable {B} (A : B.Stems)

theorem total (j t : ℕ) (w : Mark.L) (nd : w.Nodup)
    (e : Steps w (fun p r => form (d.ab (B.segment j p)) (B.side t) =
      A.pos j t (p::r) - A.pos j t r + (if p = t then flow c j p else 0))) :
    form (d.ab (route (B.segment j) w)) (B.side t) =
      A.pos j t w - A.pos j t [] + if t ∈ w then flow c j t else 0 := by
  induction w with
  | nil => simp [route,Deck.ab]
  | cons p w h =>
    obtain ⟨fresh,nw⟩ := List.nodup_cons.mp nd
    rw [rCons,d.ab_mul,map_add,AddMonoidHom.add_apply,e.head,h nw e.tail]
    by_cases k : p = t
    · subst p
      simp only [fresh,if_false,if_true,List.mem_cons_self]
      ring
    · simp only [if_neg k,List.mem_cons,Ne.symm k,false_or]
      ring

include A in
theorem incidence (named : Primitive.Named g c q) (j : ℕ) (hj : j < 7)
    (t : ℕ) (ht : t ∈ c) :
    form (d.ab (B.start j)) (B.side t) = flow c j t := by
  obtain ⟨nd,_,absent⟩ := (Strip.check named).1 ⟨j,hj⟩
  rw [start,A.total j t _ nd (A.cross j hj t ht),A.returnTo j hj t ht,sub_self,zero_add]
  split
  · rfl
  · rename_i h
    exact (absent _ ht h).symm

def tours (named : Primitive.Named g c q) : Tours d c rank where
  initial := B.start
  direction := B.dir
  sign := B.sign
  path := B.stem
  incidence := A.incidence named

#print axioms tours
end Stems
end Connector
end Paving
end
end Klein.Pants.Weave
