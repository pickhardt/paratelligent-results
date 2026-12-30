import TreeIndices
import BoxCertificate
/-! The fifteen state expansions in the order of cover.cpp. Natural indices
in the triangle table run from 0 to 11, six less than the paper's labels. -/

namespace Klein.Box
open Real Finset
noncomputable section
set_option maxHeartbeats 2400000

namespace Tetra

def sign (m j : ℕ) : ℝ := if m.testBit j then 1 else -1

theorem sign_sq (m j : ℕ) : (sign m j)^2 = 1 := by unfold sign; split <;> norm_num

def link (i m j : ℕ) : Link where
  i := cuff (edge i j)
  j := cuff (edge i (j+1))
  k := cuff (other (edge i j) (edge i (j+1)))
  hi := Nat.mod_lt _ (by decide)
  hj := Nat.mod_lt _ (by decide)
  hk := Nat.mod_lt _ (by decide)
  sign := sign m j * sign m ((j+1)%count i)
  sq := by rw [mul_pow,sign_sq,sign_sq,one_mul]

def shift (i j : ℕ) : ℝ := if i < 12 then (if j=i%3 then 1 else -1) else 0

def displacement (i m j : ℕ) : Point :=
  basis (twist (edge i j)) (sign m j / 2) +
  basis (cuff (edge i j)) (sign m j / 2 * shift i j)

def route (i m : ℕ) : Route :=
  ⟨log (1/2), ((List.range (count i)).map (displacement i m)).sum,
    (List.range (count i)).map (link i m)⟩

def word (i : Fin 15) : Word :=
  ⟨2^(count i.val),by positivity,route i.val⟩

def chart (p q : Fin 12) (d : p ≠ q) : Chart := ⟨word,p,q,d⟩

theorem indices : (List.range 15).all (fun i =>
    (cycles[which i]?.getD []).length == count i &&
    (List.range (count i)).all (fun j =>
      let a := edge i j
      let b := edge i (j+1)
      let c := other a b
      a < 6 && b < 6 && a != b && a+b != 5 && c < 6 && c != a && c != b)) = true := by
  decide +kernel

theorem admissible {p q : Fin 12} {d : p ≠ q} {x : Point}
    (lengths : Fin 15 → ℝ) (expansion : ∀ i, (word i).value x = cosh (lengths i))
    (lo : ∀ i, 1.96466 ≤ lengths i)
    (hi : ∀ i, (chart p q d).retained i → lengths i ≤ 2.095) :
    (chart p q d).admissible x := by
  intro i
  change cosh 1.964659 ≤ (word i).value x ∧
    ((chart p q d).retained i → (word i).value x ≤ cosh 2.095001)
  rw [expansion]
  have h : 0 < lengths i := by linarith [lo i]
  constructor
  · rw [cosh_le_cosh,abs_of_pos h,abs_of_pos (by norm_num : (0:ℝ)<1.964659)]
    linarith [lo i]
  · intro r
    rw [cosh_le_cosh,abs_of_pos h,abs_of_pos (by norm_num : (0:ℝ)<2.095001)]
    linarith [hi i r]
end Tetra

def binary : Point := fun i =>
  if i.val < 6 then 4 * (8862963027921551 / 18014398509481984) else 8862963027921551 / 18014398509481984

def Enclosure (x c : Point) : Prop :=
  ∃ (p q : Fin 12) (d : p ≠ q),
    (Tetra.chart p q d).admissible x ∧ Rough x binary ∧
    (∀ i, |binary i-c i| ≤ 0.00000004) ∧ (Tetra.chart p q d).Tree binary (root binary)

theorem Enclosure.region {x c : Point} (e : Enclosure x c) : Region x c := by
  obtain ⟨p,q,d,w,r,h,t⟩ := e
  exact (Tetra.chart p q d).region w r h t

theorem Enclosure.close {x c : Point} (e : Enclosure x c) : Close x c := e.region.close

#print axioms Tetra.indices
#print axioms Enclosure.close
end
end Klein.Box
