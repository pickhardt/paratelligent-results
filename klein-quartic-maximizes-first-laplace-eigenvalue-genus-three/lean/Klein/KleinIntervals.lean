import XReturn

/-! # Open edges along the mirror circuit
Deleting the finitely many vertex parameters leaves the union of
the open edges. The intermediate value theorem applies in either
direction because the departure and arrival parameters are signed. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

private theorem between_marks (s : ℝ) (pos : 0 < s) (m : ℕ)
    (lt : s < mark m) (avoid : ∀ n ≤ m, s ≠ mark n) :
    ∃ n < m, mark n < s ∧ s < mark (n+1) := by
  induction m with
  | zero =>
    rw [mark_zero] at lt
    exact (lt_asymm lt pos).elim
  | succ m ih =>
    rcases lt_or_ge s (mark m) with l | l
    · obtain ⟨n,hn,h⟩ := ih l (fun k hk => avoid k (hk.trans m.le_succ))
      exact ⟨n,hn.trans m.lt_succ_self,h⟩
    · exact ⟨m,m.lt_succ_self,l.lt_of_ne (Ne.symm (avoid m m.le_succ)),lt⟩

theorem station_between (n : ℕ) (s : ℝ) (lo : mark n < s) (hi : s < mark (n+1)) :
    ∃ y ∈ Set.Ioo (-1:ℝ) 1, station n y = s := by
  have c : ContinuousOn (station n) (Set.Icc (-1:ℝ) 1) :=
    fun y hy => (pos_diff (path n) (backwards n) (mark n) y hy).continuousAt.continuousWithinAt
  have u : stop n ∈ Set.Icc (-1:ℝ) 1 := stop_in n
  have v : -stop n ∈ Set.Icc (-1:ℝ) 1 := abs_le.mp (by rw [abs_neg]; exact abs_le.mpr u)
  have r : s ∈ Set.Icc (station n (-stop n)) (station n (stop n)) := by
    rw [depart,arrive]
    exact ⟨lo.le,hi.le⟩
  obtain ⟨y,hy,e⟩ := isPreconnected_Icc.intermediate_value v u c r
  have a : y ≠ -stop n := by
    intro t
    rw [t,depart] at e
    exact lo.ne e
  have b : y ≠ stop n := by
    intro t
    rw [t,arrive] at e
    exact hi.ne e.symm
  have ends : stop n = -1 ∨ stop n = 1 := by
    unfold stop
    cases backwards n <;> simp [Glass.turn]
  refine ⟨y,⟨hy.1.lt_of_ne ?_,hy.2.lt_of_ne ?_⟩,e⟩
  · rcases ends with h|h
    · exact fun eq => b (eq.symm.trans h.symm)
    · rw [h] at a
      exact Ne.symm a
  · rcases ends with h|h
    · rw [h,neg_neg] at a
      exact a
    · rw [h] at b
      exact b

theorem station_open (s : ℝ) (hs : s ∈ Set.Ioo 0 (mark 18))
    (avoid : ∀ n ≤ 18, s ≠ mark n) :
    ∃ n < 18, ∃ y ∈ Set.Ioo (-1:ℝ) 1, station n y = s := by
  obtain ⟨n,h,lo,hi⟩ := between_marks s hs.1 18 hs.2 avoid
  exact ⟨n,h,station_between n s lo hi⟩

#print axioms mark_pos
#print axioms station_open
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
