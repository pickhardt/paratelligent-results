import LCHits

/-! # The two complementary arcs between marked points -/
namespace Klein.Primitive
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 24000

namespace Lifted
variable {l : ℕ → ℝ}

def arc (L r s : ℝ) := if r < s then s-r else s-r+L

theorem both {L r s : ℝ} (a : r ∈ Set.Ico (0:ℝ) L) (b : s ∈ Set.Ico (0:ℝ) L)
    (n : r ≠ s) : 0 < arc L r s ∧ arc L r s < L := by
  unfold arc
  obtain ⟨_,_⟩ := a
  obtain ⟨_,_⟩ := b
  rcases lt_or_gt_of_ne n with h|h
  · rw [if_pos h];constructor <;> linarith
  · rw [if_neg (not_lt.mpr h.le)];constructor <;> linarith

theorem reverse (s : ℝ) (u : V) : ray s (-u) = ray (-s) u := by
  simp [ray]

theorem unit_neg {u : V} (h : unit u) : unit (-u) := by simpa [unit,dot] using h

namespace Family
variable (a : Family l)

theorem forward (i : ℕ) (r s : ℝ) : a.path i (r+arc (l i) r s) = a.path i s := by
  unfold arc
  split
  · rw [add_sub_cancel]
  · rw [← add_assoc,add_sub_cancel,a.primitive]

theorem back (i : ℕ) (r s : ℝ) :
    a.path i (r + -(l i - arc (l i) r s)) = a.path i s := by
  rw [show r + -(l i - arc (l i) r s) = r + arc (l i) r s - l i by ring,
    (a.primitive i).sub_eq,a.forward]

structure Sides (i : ℕ) (r s : ℝ) where
  x : ℝ
  y : ℝ
  pos : 0 < x ∧ 0 < y
  sum : x+y = l i
  u : V
  sign : u = a.tangent i r ∨ u = -a.tangent i r
  valid : unit u
  head : a.proj (a.path i r) (ray x u) = a.path i s
  tail : a.proj (a.path i r) (ray y (-u)) = a.path i s

def sides {i : ℕ} {r s : ℝ} (hr : r ∈ Set.Ico 0 (l i)) (hs : s ∈ Set.Ico 0 (l i))
    (n : r ≠ s) : a.Sides i r s where
  x := arc (l i) r s
  y := l i - arc (l i) r s
  pos := ⟨(both hr hs n).1, sub_pos.mpr (both hr hs n).2⟩
  sum := by ring
  u := a.tangent i r
  sign := Or.inl rfl
  valid := a.speed i r
  head := by rw [a.exponential,a.forward]
  tail := by rw [reverse,a.exponential,a.back]

namespace Sides
variable {a} {i : ℕ} {r s : ℝ} (d : a.Sides i r s)

def swap : a.Sides i r s where
  x := d.y
  y := d.x
  pos := d.pos.symm
  sum := (add_comm _ _).trans d.sum
  u := -d.u
  sign := by rcases d.sign with h|h <;> simp [h]
  valid := unit_neg d.valid
  head := d.tail
  tail := by rw [neg_neg]; exact d.head

include d in
theorem min : ∃ b : a.Sides i r s, b.x ≤ b.y := by
  rcases le_total d.x d.y with h|h
  · exact ⟨d,h⟩
  · exact ⟨d.swap,h⟩

end Sides
end Family

end Lifted
end
end Klein.Primitive
