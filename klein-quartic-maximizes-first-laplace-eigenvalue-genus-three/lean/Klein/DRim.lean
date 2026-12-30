import DSides
import CXLoop

/-! # Incidence of seams and cuffs
Distinct cuff edges have disjoint vertex sets. A transverse edge can
only meet a cuff at one of its two vertices. -/
namespace Klein.Hexagonal
open Real Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 900000

theorem LiesOn.index {i k : Fin 6} {x : Hull} (h : LiesOn i x) (hk : x.val k ≠ 0) :
    k = i ∨ k = i+1 := by
  by_contra! he
  exact hk (h k he.1 he.2)

theorem rim_unique {j k : Fin 3} {a d s t : ℝ} (h : rim j a s = rim k d t) : j = k := by
  have distinct : ∀ l m : Fin 3, ∀ i : Fin 6,
      (i = 2 * (l.val : Fin 6) ∨ i = 2 * (l.val : Fin 6) + 1) →
      (i = 2 * (m.val : Fin 6) ∨ i = 2 * (m.val : Fin 6) + 1) → l = m := by decide
  have nonzero : ∃ i : Fin 6, (rim j a s).val i ≠ 0 := by
    by_contra! zero
    have sum := (rim j a s).property.2
    simp [zero] at sum
  obtain ⟨i,hi⟩ := nonzero
  exact distinct j k i ((rim_liesOn j a s).index hi)
    ((rim_liesOn k d t).index (h ▸ hi))

theorem arc_weights (i : Fin 6) {a s : ℝ} (ha : 0 < a) (hs : s ∈ Icc 0 a) :
    (arcPoint i a s).val i = sinh (a-s) / (sinh (a-s) + sinh s) ∧
    (arcPoint i a s).val (i+1) = sinh s / (sinh (a-s) + sinh s) := by
  have ne : ∀ j : Fin 6, j ≠ j+1 := by decide
  constructor
  · simpa [ne i,(ne i).symm] using
      arc_eval i ha hs (fun l => if l = i then 1 else 0)
  · simpa [ne i,(ne i).symm] using
      arc_eval i ha hs (fun l => if l = i+1 then 1 else 0)

theorem rim_end {j k : Fin 3} {a s t : ℝ} (ha : 0 < a) (hs : s ∈ Icc 0 a)
    (h : rim j a s = seamPoint k t) : s = 0 ∨ s = a := by
  by_contra! interior
  let i := 2 * (j.val : Fin 6)
  have both := arc_weights i ha hs
  have hi : (rim j a s).val i ≠ 0 := both.1.trans_ne
    (div_pos (sinh_pos_iff.mpr (sub_pos.mpr (lt_of_le_of_ne hs.2 interior.2)))
      (denominator ha hs)).ne'
  have hi' : (rim j a s).val (i+1) ≠ 0 := both.2.trans_ne
    (div_pos (sinh_pos_iff.mpr (lt_of_le_of_ne hs.1 (Ne.symm interior.1)))
      (denominator ha hs)).ne'
  have disjoint : ∀ l m : Fin 3,
      let u := 2 * (l.val : Fin 6)
      let v := 2 * (m.val : Fin 6) + 1
      (u = v ∨ u = v+1) → (u+1 = v ∨ u+1 = v+1) → False := by decide
  rw [h] at hi hi'
  exact disjoint j k ((seamPoint_liesOn k t).index hi) ((seamPoint_liesOn k t).index hi')

#print axioms rim_unique
#print axioms rim_end
end
end Klein.Hexagonal
