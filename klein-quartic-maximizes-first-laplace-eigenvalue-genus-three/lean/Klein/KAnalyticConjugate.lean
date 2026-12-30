import KAnalyticTrial

/-! Conjugating coefficients means conjugating both the argument and
the output. On a real edge the argument is unchanged, so the resulting
field is exactly the conjugate used in the stress tensor. -/
namespace Klein.Column
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000

namespace Slice
structure Reflected (s : Slice) : Prop where
  coord : ∀ y, conj (s.z (conj y)) = s.w y
  vel : ∀ y, conj (s.d (conj y)) = s.e y

theorem Reflected.flip {s : Slice} (h : Reflected s) : Reflected s.flip := by
  constructor
  · intro y
    change conj (s.w (conj y)) = s.z y
    rw [← h.coord]
    simp
  · intro y
    change conj (s.e (conj y)) = s.d y
    rw [← h.vel]
    simp

theorem straight_reflected (r : ℝ) (hr : ‖(r:ℂ)‖ ≤ 0.301) (θ : ℝ) (normal : Bool) :
    Reflected (straight r hr θ normal) := by
  constructor <;> intro y <;> simp [straight,line,center,map_ofNat]

private theorem spiral_reflected (y : ℂ) :
    conj (spiral (-(Complex.I * angle)) (conj y)) = spiral (Complex.I * angle) y := by
  unfold spiral center
  rw [← Complex.exp_conj]
  simp [map_ofNat]

theorem circular_reflected (normal : Bool) : Reflected (circular normal) := by
  constructor
  · intro y
    simp only [circular,arc,map_sub,map_mul,Complex.conj_ofReal,spiral_reflected]
  · intro y
    simp only [circular,arc,map_mul,spiral_reflected]

theorem mirror_reflected (s : ℕ) (normal : Bool) : Reflected (mirror s normal) := by
  unfold mirror
  split
  · exact straight_reflected _ _ _ _
  split
  · exact straight_reflected _ _ _ _
  · exact circular_reflected _

theorem Reflected.monomial_conj {s : Slice} (h : Reflected s)
    (d : Bool) (p q : ℕ) (y : ℂ) :
    conj (s.monomial d p q (conj y)) = s.flip.monomial d p q y := by
  have w : conj (s.w (conj y)) = s.z y := h.flip.coord y
  have e : conj (s.e (conj y)) = s.d y := h.flip.vel y
  cases d <;> simp [monomial,Slice.flip,h.coord,h.vel,w,e]
end Slice

namespace Trial
theorem conjugateTrace_field {t : EdgeTrace} (h : Slice.Reflected t.path)
    (d : Bool) (y : ℂ) :
    (conjugateTrace t).field d y = conj (t.field d (conj y)) := by
  unfold EdgeTrace.field Slice.component
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Slice.modePair,conjugateTrace,map_add,map_mul,Complex.conj_ofReal,
    h.monomial_conj,h.flip.monomial_conj]

theorem mirror_conjugate (s k : ℕ) (normal d : Bool) (y : ℂ) :
    (conjugateTrace (trace s k normal)).field d y =
      conj ((trace s k normal).field d (conj y)) :=
  conjugateTrace_field (Slice.mirror_reflected s normal) d y

theorem real_conjugate (s k : ℕ) (normal d : Bool) (y : ℝ) :
    (conjugateTrace (trace s k normal)).field d y =
      conj ((trace s k normal).field d y) := by
  rw [mirror_conjugate,Complex.conj_ofReal]

#print axioms mirror_conjugate
end Trial
end
end Klein.Column
