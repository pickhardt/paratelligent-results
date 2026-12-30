import SeventeenHeight
import SeventeenBranches
import SeventeenMeasure
import SixteenEven

/-! # Differentiation of the sum over the actual fiber

Above a nearby point, the branches remaining in the closed band
are in bijection with its fiber. Every discarded branch contributes
zero to the extended profile. The sum is therefore locally a fixed
finite sum, and its differential includes every branch at the center.
-/
namespace Bolza.Tube.Parametrization
open Set Filter Topology
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000
variable {S X : Type} {ξ : ℝ}

private theorem sum_extended (e : Eigenmode ξ) (s t : Finset (S × ℝ))
    (v : S × ℝ → S × ℝ) (hv : Set.BijOn v {y | y ∈ s ∧ v y ∈ band S} ↑t) :
    (∑ y ∈ t, e.profile y.2) = ∑ y ∈ s, e.profile (v y).2 := by
  classical
  let a := s.filter (fun y => v y ∈ band S)
  have ha : Set.BijOn v (↑a : Set (S × ℝ)) ↑t := by
    rw [show (↑a : Set (S × ℝ)) = {y | y ∈ s ∧ v y ∈ band S} from Finset.coe_filter _ _]
    exact hv
  calc
    _ = ∑ y ∈ a, e.profile (v y).2 :=
      (Finset.sum_nbij v (fun _ h => ha.mapsTo h) ha.injOn ha.surjOn (fun _ _ => rfl)).symm
    _ = _ := by
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro y hy hn
      apply e.profile_zero
      by_contra! h
      exact hn (Finset.mem_filter.mpr ⟨hy,mem_univ _,abs_le.mp h.le⟩)

private theorem profile_deriv (e : Eigenmode ξ) (g : ℂ → ℝ) (t : ℝ) (n : ℂ)
    (hg : g 0 = t) (dg : HasFDerivAt g ((1/R) • innerSL ℝ n) 0) :
    HasFDerivAt (e.profile ∘ g) (innerSL ℝ ((deriv e.profile t / R) • n)) 0 := by
  have df := (e.profile_C1.differentiable le_rfl (g 0)).hasDerivAt.hasFDerivAt
  convert df.comp 0 dg using 1
  apply ContinuousLinearMap.ext
  intro z
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply,innerSL_apply,
    innerSL_apply,real_inner_smul_left,hg,smul_eq_mul,smul_eq_mul]
  ring

variable [TopologicalSpace S] [CompactSpace S] [T2Space S] [TopologicalSpace X] [T2Space X]
    {p : S × ℝ → X} {chart : X → ℂ → X} (b : Parametrization p chart)
    (L : X → Finset (S × ℝ)) (hL : ∀ x y, y ∈ L x ↔ y ∈ band S ∧ p y = x)
    (e : Eigenmode ξ)

include hL in
theorem regular : COne chart (fun x => ∑ y ∈ L x, e.profile y.2)
    (fun x => ∑ y ∈ L x, (deriv e.profile y.2 / R) • b.normal y) := by
  intro x
  obtain ⟨u,hu,hv⟩ := branches (band_compact S) b.proj L hL x
  let d : S × ℝ → ℂ → ℝ := fun y z => (u y (chart x z)).2
  have hd (y : S × ℝ) (hy : y ∈ L x) :=
    b.height x y ((hL x y).mp hy).2 (u y) (hu y hy).1 (hu y hy).2.1 (hu y hy).2.2
  have tc : Tendsto (chart x) (𝓝 0) (𝓝 x) := by
    simpa only [b.center] using (b.cont x).tendsto
  have eq : (fun z => ∑ y ∈ L (chart x z), e.profile y.2) =ᶠ[𝓝 (0:ℂ)]
      fun z => ∑ y ∈ L x, e.profile (d y z) := by
    filter_upwards [tc.eventually hv] with z hz
    exact sum_extended e _ _ (fun y => u y (chart x z)) hz
  constructor
  · refine ContDiffAt.congr_of_eventuallyEq ?_ eq
    apply ContDiffAt.sum (f := fun y => e.profile ∘ d y)
    exact fun y hy => e.profile_C1.contDiffAt.comp 0 (hd y hy).1
  · refine HasFDerivAt.congr_of_eventuallyEq ?_ eq
    rw [map_sum]
    apply HasFDerivAt.sum (A := fun y => e.profile ∘ d y)
    intro y hy
    apply profile_deriv e (d y) y.2 (b.normal y) _ (hd y hy).2
    simp only [d,b.center,(hu y hy).1]

#print axioms regular
end
end Bolza.Tube.Parametrization
