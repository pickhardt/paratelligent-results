import KDensityMath
namespace Klein.KDensity
open Klein.Fix Klein.Play Klein.Column Finset
noncomputable section
set_option maxHeartbeats 1600000

theorem get_tab {α : Type} (n : ℕ) (f : ℕ → α) (i : ℕ) :
    (tab n f).get i = f i := by simp [Tab.get,tab]

theorem total {f : ℕ → B} {g : ℕ → ℝ} (n : ℕ)
    (a : ∀ i ∈ range n, (f i).Has (g i)) : (totalB f n).Has (∑ i ∈ range n, g i) := by
  induction n with
  | zero => simpa [totalB] using B.zero_has
  | succ n ih =>
    rw [totalB,sum_range_succ]
    exact (ih (fun i hi => a i (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi))))).add (a n (mem_range.mpr (Nat.lt_succ_self n)))

theorem radial_has (n a : ℕ) : (radialB n a).Has (radial n a) := by
  unfold radialB radial
  dsimp only
  split
  · exact B.rat_has _ _
  · exact B.zero_has

theorem local_has (e : ℤ) (i a : ℕ) : (localB e i a).Has (localCoeff e i a) := by
  have m (t : ℕ) := (B.ofInt_has (mult e i t)).mul (radial_has (mdeg i) t)
  unfold localB localCoeff
  dsimp only
  split
  · exact m a
  · exact (m a).sub (m (a-1))

theorem convolution_has (e : ℤ) (i j s : ℕ) :
    (convolutionB ((radialData e).get i) ((radialData e).get j) s).Has
      (convolution e i j s) := by
  apply total
  intro a _
  simp only [radialData,get_tab]
  split
  · exact (local_has e i a).mul (local_has e j (s-a))
  · exact B.zero_has

theorem coeffPair_has (e : ℤ) (d p i : ℕ) :
    (coeffsB (radialData e) d p i).Has (coeffPair e d p i) := by
  unfold coeffsB coeffPair
  dsimp only
  split
  · exact convolution_has e i (i+7*d) _
  · exact B.zero_has

theorem coeffNorm_has (e : ℤ) (d p : ℕ) :
    (coeffNormB (tab (count d) (crossB d))
      (tab (count d) (coeffsB (radialData e) d p)) e d p).Has (coeffNorm e d p) := by
  have a : (totalB (fun i => (crossB d i).1 * coeffsB (radialData e) d p i) (count d)
      - B.ofInt (offset e d p)).Has (re e d p) := by
    apply B.Has.sub _ (B.ofInt_has _)
    exact total _ fun i _ => (B.rat_has _ _).mul (coeffPair_has e d p i)
  have b : (totalB (fun i => (crossB d i).2 * coeffsB (radialData e) d p i) (count d)).Has
      (im e d p) := by
    exact total _ fun i _ => (B.rat_has _ _).mul (coeffPair_has e d p i)
  simp only [coeffNormB,get_tab]
  exact ((a.mul a).add (b.mul b)).sqrt

theorem power_has (n : ℕ) : (powerB n).Has ((301/1000:ℝ)^n) := by
  induction n with
  | zero => simpa [powerB] using B.one_has
  | succ n ih =>
    have a : (B.rat 301 1000).Has (301/1000:ℝ) := by
      convert B.rat_has 301 1000 using 1
    rw [pow_succ']
    exact a.mul ih


end
end Klein.KDensity
