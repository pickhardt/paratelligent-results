import RealConformal

/-! Almost every point maps to a regular finite point. The argument
uses only injectivity, nonatomicity and finiteness of the branch set. -/
namespace Bolza.Geo.Natural
open MeasureTheory PeriodSym.Curve GeoProducts PC PeriodHodge Filter Topology Quintic
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 1300000

theorem regular_image (ρ : Point → ℝ) {q : Quintic}
    (f : base.Curve ≃ₜ q.Curve) :
    ∀ᵐ p ∂SheetArea.measure ρ, ∃ z : {r : ℂ × ℂ // r.2^2 = q.f r.1},
      z.val.2 ≠ 0 ∧ f (basePoint.symm p) = some z := by
  letI := SheetArea.nonatomic ρ
  let bad : Set q.Curve := insert none ((fun x => q.aff (x,0)) '' {x | q.f x = 0})
  have fin : bad.Finite := (((q.horner.count q.simple).1).image _).insert none
  let seen := (fun r => basePoint (f.symm r)) '' bad
  have negligible : SheetArea.measure ρ seen = 0 := (fin.image _).measure_zero _
  have avoid : ∀ᵐ p ∂SheetArea.measure ρ, p ∉ seen := by
    rw [ae_iff]
    simpa using negligible
  filter_upwards [avoid] with p hp
  have ok : f (basePoint.symm p) ∉ bad := by
    intro h
    exact hp ⟨_,h,by simp⟩
  cases k : f (basePoint.symm p) with
  | none => exact (ok (by rw [k]; exact Set.mem_insert _ _)).elim
  | some z =>
    refine ⟨z,?_,rfl⟩
    intro e
    apply ok
    rw [k]
    refine Set.mem_insert_of_mem _ ⟨z.val.1,?_,?_⟩
    · change q.f z.val.1 = 0
      rw [←z.property,e]
      norm_num
    · rw [←e]
      exact q.aff_eq _ z.property

#print axioms regular_image
end
end Bolza.Geo.Natural
