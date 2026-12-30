import RSeamBase
import QDInverse

/-! A common sequence for two copies of a seam follows from ordinary
points accumulating in just one of the disks. Analytic inversion gives
the parameter of the matching point in the other disk. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory ComplexTest Symmetry.Canonical Filter Topology
open _root_.Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 26000
variable {S : Type} [TopologicalSpace S] [MeasurableSpace S]
  {μ : Measure S} {d : Trivialization μ}

namespace Disks
variable (b : Disks d)

private theorem adjusted {α : Type} {l : Filter α} {s : α → ℂ} (h : Tendsto s l (𝓝 0))
    (e : Bool) : Tendsto (fun t => direct e (s t)) l (𝓝 0) := by
  have d : Continuous (direct e) := (direct e).toLinearMap.continuous_of_finiteDimensional
  have u := d.continuousAt (x := 0)
  rw [ContinuousAt,map_zero] at u
  exact u.comp h

theorem overlap (x y : S) (h : SamePoint (b.p x) (b.p y)) :
    ∃ z : ℂ → ℂ, Tendsto z (𝓝 0) (𝓝 0) ∧
      ∀ᶠ t in 𝓝 (0:ℂ), SamePoint (b.p (d.pt x t)) (b.p (d.pt y (z t))) := by
  have n : b.germ x 0 ≠ 0 := by rw [b.germ_zero]; exact (b.frame x).basepoint
  have a : SamePoint (b.germ x 0) (b.germ y 0) := by
    rw [b.germ_zero,b.germ_zero]
    exact ((b.center_lift x).trans h).trans (b.center_lift y).symm
  obtain ⟨v,r,hv,hr,v0,r0,hc⟩ := lift_germ _ _ (b.germ_holo x) (b.germ_holo y)
    (b.germ_curve x) (b.germ_curve y) n (b.germ_reg y) a
  have tv : Tendsto v (𝓝 0) (𝓝 0) := by simpa only [v0] using hv.continuousAt.tendsto
  have tx := adjusted (tendsto_id : Tendsto id (𝓝 (0:ℂ)) (𝓝 0)) (d.orientation x)
  have ty := tv.comp tx
  refine ⟨_,adjusted ty (d.orientation y),?_⟩
  filter_upwards [tx.eventually (b.germ_center x),ty.eventually (b.germ_center y),
    tx.eventually hc,tx.eventually (hr.continuousAt.eventually_ne r0)] with t hx hy eq ne
  have e : direct (d.orientation x) (direct (d.orientation x) (id t)) = t := by
    cases d.orientation x <;> simp [direct_value]
  rw [e] at hx
  exact ((b.center_lift _).symm.trans hx.symm).trans
    ((SamePoint.trans ⟨_,ne,eq⟩ hy).trans (b.center_lift _))

theorem join (h : InteriorDense b) : Meets b := by
  intro x y e
  obtain ⟨z,hz,a⟩ := b.overlap x y e
  obtain ⟨s,hs,us⟩ := h x
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.eventually a)
  have v := hs.comp (tendsto_add_atTop_nat N)
  exact ⟨_,_,v,hz.comp v,fun n =>
    (us (n+N) _ (hN (n+N) (Nat.le_add_left _ _)).symm).symm⟩

#print axioms overlap
#print axioms join
end Disks
end
end Klein.Stability.Tiles.Triangulation
