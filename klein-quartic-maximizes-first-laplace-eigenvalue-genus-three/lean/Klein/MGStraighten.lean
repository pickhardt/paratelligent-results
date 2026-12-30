import MGWidth
/-! # Straightening the angular coordinates on the sleeve

At level s straighten the two disjoint strands to phase difference
one half. The piecewise linear angular change has positive slopes
and fixes zero and one. The common winding is left unchanged. -/
namespace Klein.Pants.Weave
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

namespace Paving
open Strip
variable {l : ℕ → ℝ} {a : Surface l} {rank : ℕ → ℕ}
  {d : Deck a} {c g q : Mark.L} {x : Point}

open Set
namespace Tracks
variable (b : Tracks a c q rank) (named : Primitive.Named g c q) (m : Match a g c q rank)


def squeeze (w r : ℝ) := r + (2*w-1) * min r (1-r)

theorem endpoints (w : ℝ) :
    squeeze w 0 = 0 ∧ squeeze w (1/2) = w ∧ squeeze w 1 = 1 := by
  norm_num [squeeze]
  ring

theorem slope (w : ℝ) (h : 0 < w ∧ w < 1) :
    Continuous (squeeze w) ∧ StrictMono (squeeze w) := by
  constructor
  · unfold squeeze
    fun_prop
  intro x y e
  have u := mul_pos h.1 (sub_pos.mpr e)
  have v := mul_pos (sub_pos.mpr h.2) (sub_pos.mpr e)
  unfold squeeze
  rcases le_total x (1-x) with a|a
  · rw [min_eq_left a]
    rcases le_total y (1-y) with k|k
    · rw [min_eq_left k]
      linarith only [u]
    · rw [min_eq_right k]
      have p := mul_nonneg h.1.le (sub_nonneg.mpr a)
      have q := mul_nonneg (sub_nonneg.mpr h.2.le) (sub_nonneg.mpr k)
      rcases a.eq_or_lt with g|g
      · have f := mul_pos (sub_pos.mpr h.2) (sub_pos.mpr (show 1-y < y by linarith))
        linarith only [p,f]
      · have f := mul_pos h.1 (sub_pos.mpr g)
        linarith only [q,f]
  · rw [min_eq_right a,min_eq_right (show 1-y ≤ y by linarith)]
    linarith only [v]

def offset (q : Mark.L) (p t : ℕ) : ℝ := if t = low q p then 0 else 1/2

def angular (p t : ℕ) (s : ℝ) := offset q p t + (b.turns t p : ℝ) * s

def straight (p : ℕ) (s z : ℝ) :=
  b.chart p s (Int.fract (b.coord p (low q p) s +
    squeeze (b.width p s) (Int.fract (z - (b.turns (low q p) p : ℝ) * s))))

theorem shift (x t : ℝ) : Int.fract (Int.fract (x+t) - t) = Int.fract x := by
  rw [show Int.fract (x+t) - t = x + ((-⌊x+t⌋ : ℤ) : ℝ) by
    rw [Int.fract,Int.cast_neg];ring,Int.fract_add_intCast]

include named m in
theorem observe (p : ℕ) (hp : p ∈ c) (t : ℕ) (ht : t ∈ q) (ct : cross t p = true)
    (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    a.path (rank t) (b.time p t s) = b.straight p s (Int.fract (b.angular p t s)) := by
  obtain ⟨_,_,ne,_,_,u⟩ := two named p hp
  have turns' : b.turns t p = b.turns (low q p) p := by
    rcases u t ht ct with rfl|rfl
    · rfl
    · exact b.matchTurns named m hp
  have e := endpoints (b.width p s)
  rw [b.actual p hp t ht ct _ hs,straight,angular,turns',shift,←b.reduce]
  rcases u t ht ct with rfl|rfl
  · rw [offset,if_pos rfl,Int.fract_zero,e.1,add_zero]
  · rw [offset,if_neg ne.symm,Int.fract_eq_self.mpr (by norm_num : (0:ℝ) ≤ 1/2 ∧ (1:ℝ)/2 < 1),
      e.2.1,width,add_sub_cancel]

#print axioms observe
#print axioms slope
end Tracks
end Paving
end
end Klein.Pants.Weave
