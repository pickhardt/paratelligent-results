import RScalar
import Mathlib.Data.Set.Card

/-! # The counting inputs for the reference surface

The inequalities below are precisely the finite-window counts with
multiplicity of Fortier Bourque and Petri, Section 5. We use extended
cardinality so no separate finiteness assumption can mask an infinite
window. The scalar comparison theorem only needs finite tests.
-/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Atlas
open scoped ENat
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 37000

structure QuarticCounts (e : ℕ → ℝ) : Prop where
  lower : 0.71 < e 1
  upper : e 1 ≤ 2 * (4 - Real.sqrt 7)
  multiple : ∀ j, 0 < e j → e j ≤ 7.85 → 6 ≤ {i | e i = e j}.encard
  low : {i | e i ∈ Set.Icc (0.71:ℝ) 2.575}.encard < 6
  middle : {i | e i ∈ Set.Icc (2.575:ℝ) 5.5}.encard < 12

namespace QuarticCounts
variable {e : ℕ → ℝ}

private theorem small {t : Set ℕ} {k : ℕ} (h : t.encard < k) (s : Finset ℕ)
    (p : ∀ i ∈ s, i ∈ t) : s.card < k := by
  have a : (s : Set ℕ) ⊆ t := fun i hi => p i hi
  have q := (Set.encard_mono a).trans_lt h
  rw [Set.encard_coe_eq_coe_finsetCard] at q
  exact_mod_cast q

def scalar (c : QuarticCounts e) (m : Monotone e) (z : e 0 = 0) : ScalarSpectrum (e 1) where
  eigen := e
  monotone := m
  zero := z
  one := rfl
  lower := c.lower
  upper := c.upper
  multiplicity j hj b := by
    obtain ⟨t,h,r⟩ := Set.exists_subset_encard_eq (c.multiple j hj b)
    have ft : t.Finite := Set.encard_lt_top_iff.mp (by rw [r]; exact ENat.coe_lt_top 6)
    refine ⟨ft.toFinset,?_,fun i hi => h (ft.mem_toFinset.mp hi)⟩
    rw [ft.encard_eq_coe_toFinset_card] at r
    exact (show ft.toFinset.card = 6 by exact_mod_cast r).ge
  low := small (k:=6) (by simpa using c.low)
  middle := small (k:=12) (by simpa using c.middle)

#print axioms scalar
end QuarticCounts
end
end Klein.Stability.Tiles.Triangulation.Standard
