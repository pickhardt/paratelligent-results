import MGTracks

/-! # Ordered endpoints determine the integer part of the twist -/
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


include named m

theorem between {p : ℕ} (hp : p ∈ c) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
    0 < b.width p s ∧ b.width p s < 1 := by
  obtain ⟨hl,hr,_,cr,cr',_⟩ := two named p hp
  have cont : ContinuousOn (b.width p) (Icc 0 s) := by
    refine ContinuousOn.mono (s:=Icc 0 1) ?_ (Icc_subset_Icc_right hs.2)
    exact ((b.cont _ hp _ hr cr').sub continuousOn_const).sub
      ((b.cont _ hp _ hl cr).sub continuousOn_const)
  have lo : 0 < b.width p 0 := sub_pos.mpr (b.incoming p hp)
  have hi : b.width p 0 < 1 := lt_of_le_of_lt
    (sub_le_self _ (Int.fract_nonneg (b.phase p (low q p) 0))) (Int.fract_lt_one _ )
  constructor
  · by_contra! e
    obtain ⟨u,hu,e'⟩ := intermediate_value_Icc' hs.1 cont (show (0:ℝ) ∈ Icc _ _ from ⟨e,lo.le⟩)
    exact b.avoid named m p hp u ⟨hu.1,hu.2.trans hs.2⟩ 0 (by simpa using e')
  · by_contra! e
    obtain ⟨u,hu,e'⟩ := intermediate_value_Icc hs.1 cont (show (1:ℝ) ∈ Icc _ _ from ⟨hi.le,e⟩)
    exact b.avoid named m p hp u ⟨hu.1,hu.2.trans hs.2⟩ 1 (by simpa using e')

theorem matchTurns {p : ℕ} (hp : p ∈ c) :
    b.turns (high q p) p = b.turns (low q p) p := by
  let h := high q p
  let i := low q p
  obtain ⟨lo,hi⟩ := b.between named m hp 1 (by simp)
  let d := b.turns h p - b.turns i p
  have e : (d:ℝ) = b.width p 1 - (Int.fract (b.phase p h 1) - Int.fract (b.phase p i 1)) := by
    simp only [d,turns,width,coord,Int.fract,Int.cast_sub,h,i]
    ring
  have a : 0 < Int.fract (b.phase p h 1) - Int.fract (b.phase p i 1) := sub_pos.mpr (b.outgoing p hp)
  have t := Int.fract_lt_one (b.phase p h 1)
  have u := Int.fract_nonneg (b.phase p i 1)
  have j : (-1:ℝ) < d ∧ (d:ℝ) < 1 := by constructor <;> linarith only [e,lo,hi,a,t,u]
  have v : -1 < d ∧ d < 1 := by exact_mod_cast j
  exact sub_eq_zero.mp (show d = 0 by omega)

#print axioms matchTurns
end Tracks
end Paving
end
end Klein.Pants.Weave
