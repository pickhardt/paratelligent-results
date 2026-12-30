import FourteenTensorForms

/-! Verify symmetry after changing bases. The diagonal polynomial
and the ordered tensor norm then describe the same Bombieri data. -/
namespace Bolza.ChartTensor
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 7500

def row (C : Change) (i j : Bool) := C (unit j) i

theorem evaluate (C : Change) (x : Pair ℂ) (i : Bool) :
    C x i = contract (row C i) id x := by
  have q : C x = x false • C (unit false) + x true • C (unit true) :=
    (congrArg C (splitPair x)).trans (by rw [map_add,map_smul,map_smul])
  rw [q]
  simp only [row,contract,id_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem component₂ (C : Change) (x : Pair (Pair ℂ)) (i j : Bool) :
    adapt₂ C x i j = contract (row C i) (contract (row C j) id) x := by
  change C (fun a => C (x a) j) i = _
  rw [evaluate C _ i]
  change row C i false * C (x false) j + row C i true * C (x true) j = _
  rw [evaluate C _ j,evaluate C _ j]
  rfl

theorem component₃ (C : Change) (x : Pair (Pair (Pair ℂ))) (i j k : Bool) :
    adapt₃ C x i j k = contract (row C i) (contract (row C j) (contract (row C k) id)) x := by
  change C (fun a => adapt₂ C (x a) j k) i = _
  rw [evaluate C _ i]
  change row C i false * adapt₂ C (x false) j k + row C i true * adapt₂ C (x true) j k = _
  rw [component₂,component₂]
  rfl

theorem component₄ (C : Change) (x : Pair (Pair (Pair (Pair ℂ)))) (i j k l : Bool) :
    adapt₄ C x i j k l = contract (row C i) (contract (row C j)
      (contract (row C k) (contract (row C l) id))) x := by
  change C (fun a => adapt₃ C (x a) j k l) i = _
  rw [evaluate C _ i]
  change row C i false * adapt₃ C (x false) j k l + row C i true * adapt₃ C (x true) j k l = _
  rw [component₃,component₃]
  rfl

theorem swap {A : Type} (u v : Pair ℂ) (f : A → ℂ) (x : Pair (Pair A))
    (e : ∀ a b, x a b = x b a) :
    contract u (contract v f) x = contract v (contract u f) x := by
  rw [commute]
  exact congrArg (contract v (contract u f)) (funext fun a => funext fun b => e b a)

theorem third_symmetric (C : Change) (p : Quintic) (i j : Bool) :
    adapt₂ C (third p) i j = adapt₂ C (third p) j i := by
  rw [component₂,component₂]
  apply swap
  intro a b
  cases a <;> cases b <;> rfl

variable (C : Change) (p : Quintic) (n₂ : ℂ) (i j k l : Bool)

theorem fourth_left :
    adapt₄ C (fifth p n₂) i j k l = adapt₄ C (fifth p n₂) j i k l := by
  rw [component₄,component₄]
  apply swap
  intro a b
  funext c d
  unfold fifth
  rw [Nat.add_comm a.toNat b.toNat]

theorem fourth_middle :
    adapt₄ C (fifth p n₂) i j k l = adapt₄ C (fifth p n₂) i k j l := by
  rw [component₄,component₄]
  have e (a : Bool) := swap (row C j) (row C k) (contract (row C l) id) (fifth p n₂ a)
    (by intro b c; funext d; unfold fifth; rw [Nat.add_right_comm a.toNat b.toNat c.toNat])
  exact congrArg (contract (row C i) id) (funext e)

theorem fourth_right :
    adapt₄ C (fifth p n₂) i j k l = adapt₄ C (fifth p n₂) i j l k := by
  rw [component₄,component₄]
  have e (a b : Bool) := swap (row C k) (row C l) id (fifth p n₂ a b)
    (by intro c d; unfold fifth; rw [Nat.add_right_comm _ c.toNat d.toNat])
  exact congrArg (contract (row C i) (contract (row C j) id)) (funext fun a => funext (e a))

#print axioms third_symmetric
#print axioms fourth_left
#print axioms fourth_middle
#print axioms fourth_right
end
end Bolza.ChartTensor
