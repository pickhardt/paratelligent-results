import NGMatrix
/-! Identification of the 336 transport labels with the normalized
nonsingular matrices over the field of seven elements. -/
namespace Klein.Stability.Symmetry.Projective
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 22000

open ComplexColumn
open Klein.Column (group)
open Tiles

theorem enumeration (i : G) : item i = Atlas.rep i := by
  have p := congrArg (fun l : List Klein.Column.G => l[i.val]?) (items.trans Atlas.enumerate.symm)
  change ((List.finRange 336).map item)[i.val]? = ((List.range 336).map Atlas.rep)[i.val]? at p
  simpa [List.getElem?_eq_getElem,i.isLt] using p

theorem named (i : G) : item i ∈ group := by rw [enumeration];exact Atlas.member i

theorem item_inj : Function.Injective item := by
  intro i j e
  rw [enumeration,enumeration] at e
  have h := congrArg Atlas.index e
  rw [Atlas.encode,Atlas.encode] at h
  exact Fin.ext h

def mat (m : Column.G) : Mat := ⟨m.a,m.b,m.c,m.d⟩
def raw (m : Mat) : Column.G := ⟨m.a.val,m.b.val,m.c.val,m.d.val⟩
def rep (i : G) := mat (item i)

theorem raw_mat (m : Mat) : mat (raw m) = m := by
  ext <;> simp [raw,mat]

theorem listed (m : Column.G) (h : m ∈ group) :
    m.a < 7 ∧ m.b < 7 ∧ m.c < 7 ∧ m.d < 7 ∧ (mat m).canonical := by
  have q := (List.mem_filter.mp h).1
  simp only [List.mem_append,List.mem_flatMap,List.mem_map,List.mem_range] at q
  rcases q with ⟨b,hb,c,hc,d,hd,rfl⟩|⟨c,hc,d,hd,rfl⟩ <;>
    simp [mat,Mat.canonical] <;> omega

theorem raw_rep (i : G) : raw (rep i) = item i := by
  obtain ⟨a,b,c,d,_⟩ := listed _ (named i)
  simp only [rep,mat,raw,ZMod.val_natCast_of_lt a,ZMod.val_natCast_of_lt b,
    ZMod.val_natCast_of_lt c,ZMod.val_natCast_of_lt d]

theorem rep_inj : Function.Injective rep := by
  intro i j e
  apply item_inj
  rw [← raw_rep,← raw_rep,e]

theorem rep_zero : rep 0 = Mat.id := by
  rw [rep,enumeration]
  rfl

theorem canonical (i : G) : (rep i).canonical := (listed _ (named i)).2.2.2.2

theorem determinant (m : Column.G) (b : m.b < 7) (c : m.c < 7) :
    (mat m).det.val = m.det := by
  have le : m.c*m.b ≤ m.a*m.d+49 := by
    have p := Nat.mul_le_mul (Nat.le_of_lt c) (Nat.le_of_lt b)
    omega
  rw [Column.G.det,← ZMod.val_natCast,Nat.cast_sub le,Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
  simp only [mat,Mat.det,show ((49:ℕ):F) = 0 by decide +kernel,add_zero,mul_comm (m.c:F)]

theorem good (i : G) : (rep i).good := by
  obtain ⟨_,b,c,_,_⟩ := listed _ (named i)
  have h : (item i).det ≠ 0 := by simpa using (List.mem_filter.mp (named i)).2
  intro d
  apply h
  rw [← determinant _ b c,← show rep i = mat (item i) from rfl,d,ZMod.val_zero]
#print axioms good

end
end Klein.Stability.Symmetry.Projective

