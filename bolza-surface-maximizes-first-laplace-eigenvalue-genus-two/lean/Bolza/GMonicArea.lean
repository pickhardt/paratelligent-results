import GMonic
import RealAreaBorel
import SixteenCurve

/-! # Comparing monic and spectral area in the common centered charts

On an injective patch the two disk measures differ by the total area
4π. The center identification is a Borel isomorphism, so a finite
cover by these patches identifies the two full measures.
-/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve Quasi Quasi.Weight Metric Set Topology
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 17000

private theorem area_normalization (z : ℂ) :
    PeriodDisk.areaDensity z = ENNReal.ofReal (4*Real.pi) * ENNReal.ofReal (Disk.den z) := by
  rw [PeriodDisk.areaDensity,← ENNReal.ofReal_mul (by positivity),Disk.den,
    mul_one_div,mul_comm Real.pi,mul_div_mul_right _ _ Real.pi_ne_zero]

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} {p : X → ℂ → X} {ρ : Point → ℝ}

omit [BorelSpace X] in
private theorem monic_patch (j : X ≃ᵐ Point) (c : Tube.Centered p)
    (src : ∀ x, Disk.Chart ν (p x)) (d : MonicDisks ρ)
    (cover : ∀ x z, z ∈ ball (0:ℂ) diskRadius → j (p x z) = d.cover (j x) z)
    (x : X) : ∃ U ∈ 𝓝 x, ∀ A, MeasurableSet A → A ⊆ U →
      Surface.area ν A = (SheetArea.measure ρ).comap j A := by
  have pos : 0 < diskRadius := by
    rw [diskRadius,Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by norm_num)) (Real.cosh_pos _)
  obtain ⟨v,hv,e⟩ := c.op x
  let S := v.source ∩ ball (0:ℂ) diskRadius
  have hs : 0 ∈ S := ⟨hv,mem_ball_self pos⟩
  have os : IsOpen S := v.open_source.inter isOpen_ball
  have k : InjOn (p x) S := by rw [← e]; exact v.injOn.mono inter_subset_left
  have nb := c.move.open_at c.op c.center x 0 (mem_ball_self (by norm_num)) S
    (os.mem_nhds hs)
  rw [c.center] at nb
  refine ⟨p x '' S,nb,?_⟩
  intro A hA sub
  let T := p x ⁻¹' A ∩ S
  have ht : MeasurableSet T := ((src x).meas hA).inter os.measurableSet
  have small : T ⊆ ball (0:ℂ) 1 :=
    fun _ w => QCenter.small_ball (ball_subset_closedBall w.2.2)
  have inj : InjOn (p x) T := k.mono inter_subset_right
  have eq : p x '' T = A := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz.1
    · intro hy
      obtain ⟨z,hz,rfl⟩ := sub hy
      exact ⟨z,⟨hy,hz⟩,rfl⟩
  have im : j '' A = d.cover (j x) '' T := by
    rw [← eq,Set.image_image]
    exact Set.EqOn.image_eq (fun z hz => cover x z hz.2.2)
  have m : InjOn (d.cover (j x)) T := by
    intro z hz w hw h
    apply inj hz hw
    apply j.injective
    rwa [cover x z hz.2.2,cover x w hw.2.2]
  rw [j.measurableEmbedding.comap_apply,im,d.area _ _ ht small m,← eq,Surface.area,
    Measure.smul_apply,smul_eq_mul,(src x).area _ ht small inj]
  simp_rw [area_normalization]
  rw [lintegral_const_mul _ Disk.den_meas]

theorem monic_measure [CompactSpace X] (j : X ≃ₜ Quintic.base.Curve) (c : Tube.Centered p)
    (src : ∀ x, Disk.Chart ν (p x)) (d : MonicDisks ρ)
    (cover : ∀ x z, z ∈ ball (0:ℂ) diskRadius →
      Quintic.basePoint (j (p x z)) = d.cover (Quintic.basePoint (j x)) z) :
    MeasurePreserving (fun x => Quintic.basePoint (j x)) (Surface.area ν) (SheetArea.measure ρ) := by
  let J := j.toMeasurableEquiv.trans SheetArea.borelEquiv
  choose U nb eq using monic_patch J c src d cover
  have covers : (univ : Set X) ⊆ ⋃ x, interior (U x) :=
    fun x _ => mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (nb x)⟩
  obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subcover _ (fun _ => isOpen_interior) covers
  have total : Surface.area ν = (SheetArea.measure ρ).comap J := by
    refine Measure.ext_of_biUnion_eq_univ I.countable_toSet
      (s:=fun x => interior (U x)) (eq_univ_of_univ_subset hI) ?_
    intro x _
    ext A hA
    rw [Measure.restrict_apply hA,Measure.restrict_apply hA]
    exact eq x _ (hA.inter isOpen_interior.measurableSet) (inter_subset_right.trans interior_subset)
  change MeasurePreserving J (Surface.area ν) (SheetArea.measure ρ)
  refine ⟨J.measurable,?_⟩
  rw [total,J.measurableEmbedding.map_comap,J.surjective.range_eq,Measure.restrict_univ]

#print axioms monic_measure
end
end Bolza.Geo
