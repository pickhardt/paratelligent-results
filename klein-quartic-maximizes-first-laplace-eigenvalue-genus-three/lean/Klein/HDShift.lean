import HDWord
import HDLayout

/-! # Absorbing the winding integers into one marked point

A turn changes the corresponding Fenchel–Nielsen twist by a full
circumference. The half-turns of an individual word need only agree
with those of the common twist on the cuffs traversed by that word. -/
namespace Klein.Pants
open Box Box.Tetra Mark
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000

def adjust (x : Point) (m : ℕ → ℤ) : Point := fun k =>
  if k.val < 6 then x k else x k + 2*(m (k.val-6):ℝ)*x (cuff (k.val-6))

def wind (c : L) (t i : ℕ) (n : Pf.Matrix) (r : ℕ → ℤ) (j : ℕ) :=
  r j + 2*n t (name c (edge i j))

def turns (c : L) (m : ℕ → ℤ) (j : ℕ) := m (name c j)

variable {g c q : L} {t i : ℕ} {x : Point} {m : ℕ → ℤ} {n : Pf.Matrix}

theorem adjust_cuff (p : ℕ) : adjust x m (cuff p) = x (cuff p) :=
  if_pos (Nat.mod_lt _ (by decide : 0 < 6))

theorem positive (h : Positive x) : Positive (adjust x m) := by
  intro k hk
  rw [adjust,if_pos hk]
  exact h k hk

theorem adjust_twist (p : ℕ) :
    adjust x (turns c m) (twist p) =
      x (twist p) + 2*(m (name c p):ℝ)*x (cuff p) := by
  simp [adjust,turns,twist,cuff,name]

theorem adjust_seam (i j : ℕ) : seamCosine i j (adjust x m) = seamCosine i j x := by
  simp only [seamCosine,adjust_cuff]

theorem wind_allowed {r : ℕ → ℤ} (h : Allowed i r) :
    Allowed i (wind c t i n r) := by
  intro j hj
  have a := h j hj
  unfold wind
  by_cases hi : i < 12 <;> simp only [hi,if_true,if_false] at a ⊢
  · obtain ⟨b,e⟩ := a
    exact ⟨b+n t (name c (edge i j)),by omega⟩
  · obtain ⟨b,e⟩ := a
    exact ⟨b+n t (name c (edge i j)),by omega⟩

theorem agree {i k : ℕ} {x y : Point} {r s : ℕ → ℤ}
    (a : (i < 12) ↔ (k < 12))
    (b : ∀ j < count i, block x i r j = block y k s j) : raw x i r = raw y k s := by
  have b0 := b 0 (by unfold count; split <;> decide)
  have b1 := b 1 (by unfold count; split <;> decide)
  have b2 := b 2 (by unfold count; split <;> decide)
  unfold raw
  simp only [b0,b1,b2,a]
  by_cases hi : i < 12
  · simp [a.mp hi]
  · simp [mt a.mpr hi,b 3 (by simp [count,hi])]

theorem multitwist (x : Point) (h : Fits c t i) (ht : t ∈ q ++ remaining g c q)
    (common : ∀ v ∈ q ++ remaining g c q, ∀ p ∈ Pf.support c v, n v p = m p)
    (r : ℕ → ℤ) :
    raw x i (wind c t i n r) = raw (adjust x (turns c m)) i r := by
  apply agree Iff.rfl
  intro j hj
  rw [block,block,adjust_seam,halfTurn,halfTurn,adjust_twist,adjust_cuff,wind,
    common t ht _ (h.hit j hj),Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  ring

def index (a : Fin 4) (k : Fin 3) : Fin 12 := ⟨3*a.val+k.val,by omega⟩

def promote (i : Fin 12) := i.castLE (by decide : 12 ≤ 15)

theorem index_inj {a b : Fin 4} {k j : Fin 3} (e : index a k = index b j) :
    a = b ∧ k = j := by
  have h := congrArg Fin.val e
  simp only [index] at h
  constructor <;> apply Fin.ext <;> omega

theorem rekey (x : Point) (a : Fin 4) (k : Fin 3) {r : ℕ → ℤ}
    (e : ∀ j < 3, r j = key k.val j) :
    raw x (3*a.val) r = halfTrace (promote (index a k)) x := by
  rw [← standard]
  let i := (promote (index a k)).val
  have hi : i = 3*a.val+k.val := rfl
  have b : i < 12 := by omega
  have d : 3*a.val < 12 := by omega
  have eq (j : ℕ) : edge (3*a.val) j = edge i j := by
    have u : 3*a.val / 3 = i / 3 := by omega
    simp only [edge,which,count,if_pos b,if_pos d,u]
  change _ = raw _ i (code i)
  apply agree (iff_of_true d b)
  intro j hj
  rw [count,if_pos d] at hj
  have h : r j = code i j := by rw [code,if_pos b,e j hj,show i%3 = k.val by omega]
  simp only [block,seamCosine,eq,halfTurn,h]

#print axioms multitwist
#print axioms rekey
end
end Klein.Pants
