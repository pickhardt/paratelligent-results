import DBall

/-! # A uniform chart radius

Shrink a centered isometry, allowing the center to move. A finite
subcover by half-radius balls then provides a single positive radius
that works at every point of a compact space. -/
namespace Klein.Hexagonal
open Set Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000

variable {Y : Type} [MetricSpace Y]

/-- The margin condition is imposed on both sides of the original
isometry, so the restricted map is onto the entire target ball. -/
theorem recenter_chart {x y : Y} {o : UnitVector} {r R : ℝ}
    (hr : 0 < r) (hR : 0 < R)
    (e : ↥(ball x r) ≃ᵢ ↥(ball o r))
    (he : ∀ h : x ∈ ball x r, (e ⟨x,h⟩).val = o)
    (margin : R + dist y x ≤ r) :
    ∃ (q : UnitVector) (f : ↥(ball y R) ≃ᵢ ↥(ball q R)),
      ∀ h : y ∈ ball y R, (f ⟨y,h⟩).val = q := by
  have sub : ball y R ⊆ ball x r := ball_subset_ball' margin
  let yy : ↥(ball x r) := ⟨y,sub (mem_ball_self hR)⟩
  let q := (e yy).val
  have dq : dist q o = dist y x := by
    exact (congrArg (dist q) (he (mem_ball_self hr)).symm).trans
      (e.dist_eq yy ⟨x,mem_ball_self hr⟩)
  have sub' : ball q R ⊆ ball o r := ball_subset_ball' (by rwa [dq])
  let g : ↥(ball y R) → ↥(ball x r) := fun u => ⟨u.val,sub u.property⟩
  let f : ↥(ball y R) → ↥(ball q R) := fun u => ⟨(e (g u)).val,by
    change dist (e (g u)) (e yy) < R
    rw [e.dist_eq]
    exact u.property⟩
  have iso : Isometry f := Isometry.of_dist_eq fun u v => e.dist_eq (g u) (g v)
  have onto : Function.Surjective f := by
    intro w
    let ww : ↥(ball o r) := ⟨w.val,sub' w.property⟩
    have hw : (e.symm ww).val ∈ ball y R := by
      change dist (e.symm ww) yy < R
      rw [← e.dist_eq,e.apply_symm_apply]
      exact w.property
    refine ⟨⟨_,hw⟩,Subtype.ext ?_⟩
    change (e (e.symm ww)).val = ww.val
    exact congrArg Subtype.val (e.apply_symm_apply ww)
  exact ⟨q,⟨Equiv.ofBijective f ⟨iso.injective,onto⟩,iso⟩,fun _ => rfl⟩

theorem uniform_charts [CompactSpace Y] (h : ∀ y : Y, HyperbolicAt y) :
    ∃ R > 0, ∀ y : Y, ∃ (o : UnitVector) (e : ↥(Metric.ball y R) ≃ᵢ ↥(Metric.ball o R)),
      ∀ h : y ∈ Metric.ball y R, (e ⟨y,h⟩).val = o := by
  have charts : ∀ x : Y, ∃ r > 0, ∃ (o : UnitVector) (e : ↥(ball x r) ≃ᵢ ↥(ball o r)),
      ∀ h : x ∈ ball x r, (e ⟨x,h⟩).val = o := by
    intro x
    obtain ⟨o,r,hr,e,he⟩ := h x
    exact ⟨r,hr,o,e,he⟩
  choose r hr chart using charts
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover (fun x => ball x (r x/2))
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (half_pos (hr x))⟩)
  obtain ⟨R,hR,k⟩ := uniform_finite (P:=fun x : ↥T => fun t => t ≤ r x.val/2)
    (fun _ _ _ a b => a.trans b) (fun x => ⟨_,half_pos (hr x.val),le_rfl⟩)
  refine ⟨R,hR,fun y => ?_⟩
  obtain ⟨x,hx⟩ := mem_iUnion.mp (hT (mem_univ y))
  obtain ⟨xt,hy⟩ := mem_iUnion.mp hx
  obtain ⟨o,e,he⟩ := chart x
  have b : R ≤ r x/2 := k ⟨x,xt⟩
  exact recenter_chart (hr x) hR e he (by linarith only [b,mem_ball.mp hy])

#print axioms uniform_charts
end
end Klein.Hexagonal
