import FourteenRank
import WittMoves
import Mathlib.Data.Nat.BinaryRec
import Mathlib.Data.Nat.Bits

/-! Reduction of the integral intersection form modulo two agrees
with the six-bit test of the finite search. -/
namespace Klein.Pf.Homology
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

def parity (a : ℤ) : Bool := decide (a % 2 = 1)

def code (x : Coordinates) : ℕ :=
  Nat.bit (parity (x 0)) (Nat.bit (parity (x 1)) (Nat.bit (parity (x 2))
    (Nat.bit (parity (x 3)) (Nat.bit (parity (x 4)) (Nat.bit (parity (x 5)) 0)))))

theorem bound (x : Coordinates) : code x < 64 := by
  have h (b : Bool) {k n : ℕ} (u : k < n) : Nat.bit b k < 2*n :=
    Nat.bit_lt_bit b false u
  exact h _ (h _ (h _ (h _ (h _ (h _ (by decide : 0 < 1))))))

private theorem bit_add (a b : ℤ) : parity (a + b) = (parity a ^^ parity b) := by
  unfold parity
  rw [Int.add_emod]
  have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have k : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases h with h|h <;> rcases k with k|k <;> rw [h,k] <;> decide

private theorem bit_sub (a b : ℤ) : parity (a - b) = (parity a ^^ parity b) := by
  have h : parity (-b) = parity b := by
    unfold parity
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  rw [sub_eq_add_neg,bit_add,h]

private theorem bit_mul (a b : ℤ) : parity (a * b) = (parity a && parity b) := by
  unfold parity
  rw [Int.mul_emod]
  have h : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have k : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases h with h|h <;> rcases k with k|k <;> rw [h,k] <;> decide

private theorem bit_pair (a b c d : ℤ) :
    parity (a*d - b*c) = ((parity b && parity c) ^^ (parity d && parity a)) := by
  rw [bit_sub,mul_comm a d,bit_mul,bit_mul,Bool.xor_comm]

theorem crossing (x y : Coordinates) :
    cross (code x) (code y) = parity (intersection x y) := by
  rw [Witt.crossBits,intersection]
  simp only [bit_add,bit_pair,code,Nat.testBit_bit_succ,Nat.testBit_bit_zero]

theorem signed {g : List ℕ} {M : Matrix} (v : ℕ → Coordinates)
    (labels : ∀ i ∈ g, code (v i) = i)
    (read : ∀ i ∈ g, ∀ j ∈ g, M i j = intersection (v i) (v j))
    (small : ∀ i ∈ g, ∀ j ∈ g, -1 ≤ M i j ∧ M i j ≤ 1) : Signed g M := by
  constructor
  · intro i hi
    exact (labels i hi) ▸ bound (v i)
  · intro i hi j hj
    rw [read j hj i hi,read i hi j hj,skew]
  · intro i hi j hj
    have h := crossing (v i) (v j)
    rw [labels i hi,labels j hj,← read i hi j hj,parity] at h
    simp only [h,decide_eq_true_eq]
    have u := small i hi j hj
    split <;> omega

#print axioms bound
#print axioms crossing
#print axioms signed
end Klein.Pf.Homology
