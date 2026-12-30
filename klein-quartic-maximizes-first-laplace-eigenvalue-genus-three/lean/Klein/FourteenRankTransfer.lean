import FourteenRankSpan
import Transport

/-! Identify the ordered recursive expansion with the exact signed
Pfaffians in the finite classification. No distinctness of the labels
is needed. -/
namespace Klein.Pf.Pairing
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {V : Type}

private theorem sum_opposite {U : Type} (l : List U) (f g : U → ℤ)
    (h : ∀ u, f u = -g u) : (l.map f).sum = -(l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,h]
    ring

private theorem remove_map (v : ℕ → V) (f : V → ℤ) (F : List V → ℤ) (xs : List ℕ) :
    remove f F (xs.map v) =
      (xs.zipIdx.map fun (y,j) =>
        f (v y) * (if j%2 = 0 then 1 else -1) * F ((xs.eraseIdx j).map v)).sum := by
  induction xs generalizing F with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,remove,ih,List.zipIdx_cons',List.map_cons,List.sum_cons,List.map_map]
    simp only [List.eraseIdx_cons_zero,Nat.zero_mod,if_true,mul_one]
    rw [sub_eq_add_neg]
    congr 1
    symm
    apply sum_opposite
    rintro ⟨y,j⟩
    simp only [Function.comp_apply,Prod.map,id_eq,List.eraseIdx_cons_succ,List.map_cons]
    by_cases h : j % 2 = 0
    · rw [if_pos h, if_neg (show (j+1)%2 ≠ 0 by omega)]
      ring
    · rw [if_neg h, if_pos (show (j+1)%2 = 0 by omega)]
      ring

theorem value_map (v : ℕ → V) (B : V → V → ℤ) (k : ℕ) (xs : List ℕ) :
    value B k (xs.map v) = pf k xs (fun i j => B (v i) (v j)) := by
  induction k generalizing xs with
  | zero => cases xs <;> rfl
  | succ k ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [List.map_cons,value,remove_map,pf]
      congr 1
      apply List.map_congr_left
      rintro ⟨y,j⟩ _
      dsimp only
      rw [ih]

theorem allEight {B : V → V → ℤ} {basis : List V}
    (skew : ∀ x y, B x y = - B y x) (span : Spans B basis) (len : basis.length < 8)
    (v : ℕ → V) {g : List ℕ} {M : Matrix}
    (e : ∀ i ∈ g, ∀ j ∈ g, M i j = B (v i) (v j)) :
    AllEight g M := by
  intro t ht sub
  rw [pf_congr _ _ _ (fun i j => B (v i) (v j)) (fun i hi j hj => e i (sub i hi) j (sub j hj)),
    ← value_map]
  by_contra ne
  have h := rank_bound skew span 3 (t.map v) ne
  rw [List.length_map,ht] at h
  omega

#print axioms value_map
#print axioms allEight
end Klein.Pf.Pairing
