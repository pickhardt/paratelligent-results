import ProjTurnDisk

/-! # The spectral gap and systole do not depend on the chosen angles

Rotation carries every admissible Rayleigh test to one of the same
value, and the inverse rotation carries it back. For the systole, both lifts in each test pair undergo the same rotation, preserving
every displacement before taking the infimum.
-/
namespace Bolza.Quasi.Surface
open MeasureTheory Filter Topology Set Metric PeriodDisk
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

variable {X : Type} {p : X → ℂ → X} {a : X → ℂ} (ha : ∀ x, ‖a x‖ = 1)

private theorem turn_dist (A : ℂ ≃ₗᵢ[ℝ] ℂ) (z w : ℂ) :
    coshDist (A z) (A w) = coshDist z w := by
  rw [coshDist,coshDist,← map_sub,A.norm_map,A.norm_map,A.norm_map]

include ha in
theorem turn_displacements :
    displacements (turnCharts p a) = displacements p := by
  apply Subset.antisymm
  · rintro d ⟨x,z,w,hz,hw,ne,e,rfl⟩
    let A := rotateTangent (a x) (ha x)
    refine ⟨x,A z,A w,?_,?_,A.injective.ne ne,e,(turn_dist A z w).symm⟩
    · simpa only [mem_ball,dist_zero_right,A.norm_map] using hz
    · simpa only [mem_ball,dist_zero_right,A.norm_map] using hw
  · rintro d ⟨x,z,w,hz,hw,ne,e,rfl⟩
    let A := rotateTangent (a x) (ha x)
    refine ⟨x,A.symm z,A.symm w,?_,?_,A.symm.injective.ne ne,?_,(turn_dist A.symm z w).symm⟩
    · simpa only [mem_ball,dist_zero_right,A.symm.norm_map] using hz
    · simpa only [mem_ball,dist_zero_right,A.symm.norm_map] using hw
    · change p x (A (A.symm z)) = p x (A (A.symm w))
      rwa [A.apply_symm_apply,A.apply_symm_apply]

variable [MeasurableSpace X] {ν μ : Measure X}

include ha in
private theorem unturn_tests :
    Tube.testValues ν (Tube.scaled (turnCharts p a)) ⊆ Tube.testValues ν (Tube.scaled p) := by
  rintro _ ⟨F,G,h,f,g,k,pos,rfl⟩
  refine ⟨F,_,unturn_c1 ha h,f,g,?_,pos,?_⟩
  · simpa only [LinearIsometryEquiv.norm_map] using k
  · simp only [LinearIsometryEquiv.norm_map]

include ha in
theorem turn_tests :
    Tube.testValues ν (Tube.scaled (turnCharts p a)) = Tube.testValues ν (Tube.scaled p) := by
  let b := fun x => (a x)⁻¹
  have hb (x : X) : ‖b x‖ = 1 := by simp only [b,norm_inv,ha,inv_one]
  have k : turnCharts (turnCharts p a) b = p := by
    funext x z
    change p x (a x * ((a x)⁻¹ * z)) = p x z
    rw [mul_inv_cancel_left₀ (norm_ne_zero_iff.mp ((ha x).trans_ne one_ne_zero))]
  have inv := unturn_tests (p := turnCharts p a) (ν := ν) hb
  rw [k] at inv
  exact Subset.antisymm (unturn_tests ha) inv

include ha in
theorem turn_gap : Tube.firstGap ν (turnCharts p a) = Tube.firstGap ν p :=
  congrArg sInf (turn_tests ha)

variable [TopologicalSpace X] [BorelSpace X] [CompactSpace X]

include ha in
theorem turn_systole [T2Space X] [IsProbabilityMeasure ν]
    (c : Tube.Centered p) (charts : ∀ x, Disk.Chart ν (p x)) :
    Tube.systole (turnCharts p a) = Tube.systole p := by
  obtain ⟨⟨_,⟨t⟩⟩,u⟩ := c.realized charts
  obtain ⟨⟨_,⟨s⟩⟩,v⟩ := (center_turn ha c).realized (chart_turn ha charts)
  rw [turn_displacements ha] at v
  have eq := v.unique u
  exact Real.cosh_strictMonoOn.injOn s.pos.le t.pos.le eq

/-- Measurable centered charts can be chosen without changing either
invariant in the comparison. -/
theorem Resolution.preserve [T2Space X] [IsProbabilityMeasure ν]
    (r : Resolution μ p)
    (c : Tube.Centered p) (charts : ∀ x, Disk.Chart ν (p x)) :
    ∃ a : X → ℂ, (∀ x, ‖a x‖ = 1) ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), Measurable fun x => turnCharts p a x z) ∧
      Tube.Centered (turnCharts p a) ∧ (∀ x, Disk.Chart ν (turnCharts p a x)) ∧
      Tube.firstGap ν (turnCharts p a) = Tube.firstGap ν p ∧
      Tube.systole (turnCharts p a) = Tube.systole p ∧
      ∃ s : Resolution μ (turnCharts p a), s.b = r.b ∧ s.lam = r.lam ∧ s.φ = r.φ := by
  obtain ⟨b,hb,m,c',k,t⟩ := r.recentered c charts
  exact ⟨b,hb,m,c',k,turn_gap hb,turn_systole hb c charts,t⟩

#print axioms turn_displacements
#print axioms Resolution.preserve
end
end Bolza.Quasi.Surface
