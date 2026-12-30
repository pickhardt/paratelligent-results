import RGroup

/-! Distinct translates in a closed subdisk have a uniform positive
Euclidean separation. Thus a finite union of orbits has a point
nearest the center whenever it is nonempty. -/
namespace Klein.Stability.Tiles.Triangulation
open _root_.Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000

private theorem orbit_dist {x y : ℂ} {r : ℝ} (hr : r < 1) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (ne : x ≠ y) (rel : Related Hurwitz.gamma x y) : 1-r^2 ≤ dist x y := by
  obtain ⟨f,hf,eq⟩ := rel
  have hn : f.origin ≠ 0 ∨ f.phase ≠ 1 := by
    by_contra! h
    exact ne (by simpa [Motion.atZ,h.1,h.2] using eq)
  have high : 1 ≤ f.halfTraceSq - 1 := by
    have tr := Hurwitz.lower Hurwitz.eta_spec.1 Hurwitz.eta_spec.2 hf hn
    have lo : 5 ≤ 2+3*Hurwitz.eta+Hurwitz.eta^2 := by
      linarith only [Hurwitz.eta_spec.2,sq_nonneg Hurwitz.eta]
    linarith only [tr,pow_le_pow_left₀ (by norm_num) lo 2]
  have d := f.trace_displacement (hx.trans_lt hr)
  rw [eq] at d
  have h : 0 ≤ 1-r^2 := by nlinarith only [hr,(norm_nonneg _).trans hx]
  have a : 1-r^2 ≤ 1-‖x‖^2 := sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) _
  have b : 1-r^2 ≤ 1-‖y‖^2 := sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) _
  have lower : (1-r^2)^2 ≤ ‖x-y‖^2 := by
    rw [pow_two]
    exact le_trans (mul_le_mul a b h (h.trans a))
      (le_trans (le_mul_of_one_le_left (mul_nonneg (h.trans a) (h.trans b)) high) d)
  rw [dist_eq_norm]
  nlinarith only [lower,h,norm_nonneg (x-y)]

theorem finite_orbit (E : Set ℂ) (r : ℝ) (hr : r < 1) (bound : ∀ x ∈ E, ‖x‖ ≤ r)
    (sep : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → Related Hurwitz.gamma x y) : E.Finite := by
  rcases E.eq_empty_or_nonempty with h|⟨a,ha⟩
  · rw [h]; exact Set.finite_empty
  have pos : 0 < 1-r^2 := by nlinarith only [hr,(norm_nonneg _).trans (bound a ha)]
  have sub : E ⊆ closedBall (0:ℂ) r := fun x hx => by
    rw [mem_closedBall,dist_zero_right]
    exact bound x hx
  have t := (isCompact_closedBall (0:ℂ) r).totallyBounded.subset sub
  obtain ⟨S,u,fin,cov⟩ := finite_approx_of_totallyBounded t _ pos
  refine fin.subset fun x hx => ?_
  obtain ⟨y,hy,mem⟩ := Set.mem_iUnion₂.mp (cov hx)
  have e : x = y := by
    by_contra ne
    exact (not_le_of_gt (mem_ball.mp mem))
      (orbit_dist hr (bound x hx) (bound y (u hy)) ne (sep x hx y (u hy) ne))
  exact e.symm ▸ hy

theorem least_orbit (E : Symmetry.G → Set ℂ)
    (h : ∀ i, ∀ x ∈ E i, ‖x‖ < 1)
    (sep : ∀ i, ∀ x ∈ E i, ∀ y ∈ E i, x ≠ y → Related Hurwitz.gamma x y)
    (ne : (⋃ i, E i).Nonempty) : ∃ z ∈ ⋃ i, E i, ∀ w ∈ ⋃ i, E i, ‖z‖ ≤ ‖w‖ := by
  obtain ⟨a,ha⟩ := ne
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp ha
  let D (i : Symmetry.G) := {z | z ∈ E i ∧ ‖z‖ ≤ ‖a‖}
  have fin : (⋃ i, D i).Finite := Set.finite_iUnion fun i =>
    finite_orbit _ _ (h j a hj) (fun _ hx => hx.2)
      (fun x hx y hy => sep i x hx.1 y hy.1)
  have m : a ∈ ⋃ i, D i := Set.mem_iUnion.mpr ⟨j,hj,le_rfl⟩
  obtain ⟨z,hz,u⟩ := Set.exists_min_image _ (fun z => ‖z‖) fin ⟨a,m⟩
  obtain ⟨i,hz'⟩ := Set.mem_iUnion.mp hz
  refine ⟨z,Set.mem_iUnion.mpr ⟨i,hz'.1⟩,fun w hw => ?_⟩
  rcases le_total ‖w‖ ‖a‖ with p|p
  · obtain ⟨k,hk⟩ := Set.mem_iUnion.mp hw
    exact u w (Set.mem_iUnion.mpr ⟨k,hk,p⟩)
  · exact hz'.2.trans p

#print axioms finite_orbit
#print axioms least_orbit
end
end Klein.Stability.Tiles.Triangulation

