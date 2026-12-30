import FourteenRankParity

/-! Translate the separating, homologous and circuit label tests back
to the six integer coordinates. No assumption about which curves have
these properties is made. -/
namespace Klein.Pf.Homology
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

theorem read_bit (x : Coordinates) (i : Fin 6) :
    (code x).testBit i.val = parity (x i) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  have h3 : (3 : Fin 6).val = 3 := rfl
  have h4 : (4 : Fin 6).val = 4 := rfl
  have h5 : (5 : Fin 6).val = 5 := rfl
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [h3,h4,h5,code,Nat.testBit_bit_zero,Nat.testBit_bit_succ]

theorem code_iff (x : Coordinates) {k : ℕ} (hk : k < 64) :
    code x = k ↔ ∀ i : Fin 6, parity (x i) = k.testBit i.val := by
  constructor
  · rintro rfl i
    exact (read_bit x i).symm
  · intro h
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 6
    · exact (read_bit x ⟨j,hj⟩).trans (h _)
    · have q : 64 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) (show 6 ≤ j by omega)
      exact (Nat.testBit_lt_two_pow ((bound x).trans_le q)).trans
        (Nat.testBit_lt_two_pow (hk.trans_le q)).symm

private theorem parity_eq (a b : ℤ) : parity a = parity b ↔ a % 2 = b % 2 := by
  rw [parity,parity,Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  omega

theorem zero_iff (x : Coordinates) :
    code x = 0 ↔ ∀ i, x i % 2 = 0 := by
  rw [code_iff x (by decide)]
  apply forall_congr'
  intro i
  rw [Nat.zero_testBit]
  exact parity_eq (x i) 0

theorem equal_iff (x y : Coordinates) :
    code x = code y ↔ ∀ i, x i % 2 = y i % 2 := by
  rw [code_iff x (bound y)]
  exact forall_congr' fun i => by rw [read_bit,parity_eq]

private theorem parity_plus (a b : ℤ) : parity (a+b) = (parity a ^^ parity b) := by
  unfold parity
  rw [Int.add_emod]
  have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have k : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases h with h|h <;> rcases k with k|k <;> rw [h,k] <;> decide

theorem circuit_iff (x y z : Coordinates) :
    code z = code x ^^^ code y ↔ ∀ i, z i % 2 = (x i + y i) % 2 := by
  rw [code_iff z (Nat.xor_lt_two_pow (n := 6) (bound x) (bound y))]
  apply forall_congr'
  intro i
  rw [Nat.testBit_xor,read_bit,read_bit,← parity_plus,parity_eq]

#print axioms zero_iff
#print axioms equal_iff
#print axioms circuit_iff
end Klein.Pf.Homology
