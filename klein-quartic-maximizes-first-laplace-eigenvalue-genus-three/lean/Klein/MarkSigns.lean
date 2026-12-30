import MarkPaths
namespace Klein.Mark
open Pf
set_option maxHeartbeats 1000000

/-- A witness for one pair of consecutive cuff edges. -/
def Paired (q : L) (B : Matrix) (t i j k : Nat) : Prop :=
  ∃ w ∈ q, cross w i = true ∧ cross w j = true ∧ cross w k = false ∧
    B t i * B w i = B t j * B w j

structure Paths (g c q : L) (B : Matrix) : Prop where
  cuffs : c ⊆ g
  quads : q ⊆ g
  through : ∀ i ∈ c, ∃ w ∈ q, cross w i = true
  each : ∀ t ∈ remaining g c q,
    ∃ i j k, support c t = [i,j,k] ∧
      Paired q B t i j k ∧ Paired q B t j k i ∧ Paired q B t k i j

variable {g c q : L} {B : Matrix} {ts : List L} {ids : Nat → Nat → L}

theorem pairOfTest (b : Signed g B) (h : Vanishes g B)
    (valid : ts.all (good g) = true) (qs : q ⊆ g)
    {t i j k : Nat} (ht : t ∈ g)
    (hi : i ∈ g) (hj : j ∈ g) (ti : cross t i = true) (tj : cross t j = true)
    (cert : pathTest (ts.map row) ids q t i j k = true) :
    Paired q B t i j k := by
  obtain ⟨w,hw,e⟩ := List.any_eq_true.mp cert
  simp only [Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at e
  obtain ⟨⟨⟨wi,wj⟩,wk⟩,eq⟩ := e
  refine ⟨w,hw,wi,wj,wk,?_⟩
  have z := cancel (b.toRank h) valid (ids t w)
  rw [← eq,parity,Sign.add] at z
  rw [← b.decode ht hi,← b.decode ht hj,← b.decode (qs hw) hi,← b.decode (qs hw) hj]
  simp only [entry,ti,tj,wi,wj,if_true,← term_mul]
  unfold term
  revert z
  generalize (encode B).bit (oriented t i ^^^ oriented w i) = u
  generalize (encode B).bit (oriented t j ^^^ oriented w j) = v
  cases u <;> cases v <;> decide

theorem paths (b : Signed g B) (h : Vanishes g B) (cert : check g c q ts ids = true) :
    Paths g c q B := by
  simp only [check,Bool.and_eq_true] at cert
  obtain ⟨⟨⟨⟨cg,qg⟩,th⟩,v⟩,r⟩ := cert
  have cs : c ⊆ g := fun _ hi => List.contains_iff_mem.mp (List.all_eq_true.mp cg _ hi)
  have qs : q ⊆ g := fun _ hi => List.contains_iff_mem.mp (List.all_eq_true.mp qg _ hi)
  refine ⟨cs,qs,fun i hi => List.any_eq_true.mp (List.all_eq_true.mp th i hi),?_⟩
  intro t ht
  have sub := (List.mem_filter.mp ht).1
  have a := List.all_eq_true.mp r t ht
  unfold rowTest at a
  split at a
  next i j k e =>
    have mem (x) (hx : x ∈ [i,j,k]) : x ∈ g ∧ cross t x = true := by
      rw [← e] at hx
      obtain ⟨hc,p⟩ := List.mem_filter.mp hx
      exact ⟨cs hc,p⟩
    obtain ⟨hi,ti⟩ := mem i (by simp)
    obtain ⟨hj,tj⟩ := mem j (by simp)
    obtain ⟨hk,tk⟩ := mem k (by simp)
    simp only [Bool.and_eq_true] at a
    exact ⟨i,j,k,e,
      pairOfTest b h v qs sub hi hj ti tj a.1.1,
      pairOfTest b h v qs sub hj hk tj tk a.1.2,
      pairOfTest b h v qs sub hk hi tk ti a.2⟩
  next => contradiction

#print axioms paths
end Klein.Mark
