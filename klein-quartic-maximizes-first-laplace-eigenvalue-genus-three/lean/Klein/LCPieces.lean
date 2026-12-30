import HHWinding

/-! # Reading the cut from oriented boundary flags

Each oriented occurrence contributes once with its boundary sign.
A piece has zero total oriented homology class, so every closed curve
has even intersection sum with its unoriented boundary. -/
namespace Klein.Primitive
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 24000

namespace Lifted
variable {l : ℕ → ℝ}

abbrev Flag := ℕ × Bool
def orient (v : ℕ → Coordinates) (rank : ℕ → ℕ) (u : Flag) :=
  if u.2 then v (rank u.1) else -(v (rank u.1))

theorem parity (v : ℕ → Coordinates) (rank : ℕ → ℕ) (t : ℕ) (s : List Flag) :
    ((s.map (fun u => intersection (v t) (v (rank u.1)))).sum) % 2 =
      form (v t) (s.map (orient v rank)).sum % 2 := by
  induction s with
  | nil => simp
  | cons f r ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,map_add]
    have e : form (v t) (v (rank f.1)) = intersection (v t) (v (rank f.1)) := rfl
    rw [Int.add_emod,Int.add_emod _ (form _ _),ih]
    unfold orient
    split
    · rw [e]
    · rw [map_neg,e];omega

structure Region where
  genus : ℕ
  flags : List Flag
  area : ℝ
  positive : 0 < area
  gb : area = 2*π*(2*(genus:ℝ)+flags.length-2)

namespace Region
variable (r : Region)
def piece : Piece := ⟨r.genus,r.flags.map Prod.fst⟩

theorem stable : 3 ≤ 2*r.piece.genus + r.piece.cuffs.length := by
  have h := r.positive
  rw [r.gb] at h
  have z := pos_of_mul_pos_right h (by positivity)
  have k : 2 < 2*r.genus + r.flags.length := by exact_mod_cast (sub_pos.mp z)
  simpa [piece] using k

theorem volume : r.area = 2*π*(deficit r.piece.info:ℝ) := by
  rw [r.gb]
  simp only [deficit,Piece.info,Nat.cast_sub (show 2 ≤ 2*r.piece.genus + r.piece.cuffs.length from
    le_trans (by decide : 2 ≤ 3) r.stable)]
  simp [piece]

theorem total {rows : List Region} (h : (rows.map Region.area).sum = 8*π) :
    ((rows.map Region.piece).map Piece.info |>.map deficit).sum = 4 := by
  have aux (s : List Region) : (s.map Region.area).sum =
      2*π*((((s.map Region.piece).map Piece.info).map deficit).sum:ℝ) := by
    induction s with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons,ih,x.volume,Nat.cast_add]
      ring
  rw [aux] at h
  apply Nat.cast_injective (R:=ℝ)
  apply mul_left_cancel₀ (by positivity : 2*π ≠ (0:ℝ))
  rw [h]
  norm_num
  ring

end Region

structure Complement (v : ℕ → Coordinates) (rank : ℕ → ℕ) (c : L) where
  cells : List Region
  area : (cells.map Region.area).sum = 8*π
  copies : ((cells.map Region.flags).flatten).Perm
    (c.map (fun i => (i,false)) ++ c.map (fun i => (i,true)))
  closed : ∀ r ∈ cells, (r.flags.map (orient v rank)).sum = 0

def Complement.pieces {v rank c} (q : Complement v rank c) : Pieces v rank c where
  rows := q.cells.map Region.piece
  stable p h := by
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp h
    exact r.stable
  circles := by
    simpa [List.map_flatten,Function.comp_def,Region.piece] using q.copies.map Prod.fst
  euler := Region.total q.area
  pairing p h t := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    have u := parity v rank t r.flags
    rw [q.closed _ hr,map_zero] at u
    simpa [Region.piece,Function.comp_def] using u

#print axioms Complement.pieces

end Lifted
end
end Klein.Primitive
