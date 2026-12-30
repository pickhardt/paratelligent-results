import KleinIntervals

/-! A simultaneous perturbation, including when one or both
stations are vertices. The endpoint L is included and 0 is excluded. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
open Hurwitz DeckFrame Symmetry.Canonical _root_.Metric


def away (s : ℝ) := s ∈ Set.Ioo 0 (mark 18) ∧ ∀ n ≤ 18, s ≠ mark n

theorem move_left {s t : ℝ} (hs : s ∈ Set.Ioc 0 (mark 18))
    (ht : t ∈ Set.Ioc 0 (mark 18)) (lt : t < s) :
    ∃ x : ℝ, away (s+x) ∧ away (t+x) ∧ away (t+ -x) ∧ t+ -x < s+x := by
  let B := Set.Iic (18:ℕ)
  let U := (fun n => mark n - s) '' B
  let V := (fun n => mark n - t) '' B
  let T := (fun n => t - mark n) '' B
  have f : B.Finite := Set.finite_Iic _
  have b : (U ∪ V ∪ T).Finite := ((f.image _).union (f.image _)).union (f.image _)
  have p : 0 < t := ht.1
  have q : s ≤ mark 18 := hs.2
  have w := Set.Ioo_infinite (show max (-t) ((t-s)/2) < 0 by
    rw [max_lt_iff]; constructor <;> linarith)
  obtain ⟨x,hx,no⟩ := Set.not_subset.mp (show ¬ Set.Ioo (max (-t) ((t-s)/2)) 0 ⊆ U ∪ V ∪ T
    from fun sub => w (b.subset sub))
  obtain ⟨l,r⟩ := hx
  obtain ⟨j,k⟩ := max_lt_iff.mp l
  refine ⟨x,⟨⟨by linarith,by linarith⟩,?_⟩,⟨⟨by linarith,by linarith⟩,?_⟩,
    ⟨⟨by linarith,by linarith⟩,?_⟩,by linarith⟩
  · intro n hn e
    exact no (Or.inl (Or.inl ⟨n,hn,by dsimp; linarith⟩))
  · intro n hn e
    exact no (Or.inl (Or.inr ⟨n,hn,by dsimp; linarith⟩))
  · intro n hn e
    exact no (Or.inr ⟨n,hn,by dsimp; linarith⟩)

#print axioms move_left
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
