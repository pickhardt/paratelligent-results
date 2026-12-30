import NineteenTiles
import GaussDisk
import SixteenTransfer
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # A triangular sector on a single centered cover

The systole gives injectivity on the disk of squared radius 0.41.
The Cartesian mirror inequalities place the whole reference sector
inside this disk. We use the area law for that same centered cover. -/
namespace Bolza.Triangle
open MeasureTheory Set
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000

abbrev cpx := Complex.measurableEquivRealProd.symm

theorem radius (z : Plane) : ‖cpx z‖^2 = radiusSq z := by
  simp [cpx,radiusSq,Complex.sq_norm,Complex.normSq_apply]
  ring

theorem bound {z : Plane} (hz : z ∈ T) : radiusSq z ≤ 0.23 := by
  obtain ⟨hx,hy,hs,hr,he⟩ := hz
  have k : z.2 ≤ (4/9)*z.1 := hs.trans (mul_le_mul_of_nonneg_right b_bounds.2.le hx.le)
  have u : radiusSq z ≤ (1+(4/9)^2)*z.1^2 := by
    unfold radiusSq
    linarith only [pow_le_pow_left₀ hy k 2]
  have i := pow_le_pow_left₀ (show 0 ≤ 2*z.1 by positivity) he 2
  rw [mul_pow a, show a^2 = b from Real.sq_sqrt b_bounds.1.le] at i
  have r : 0 ≤ radiusSq z := by unfold radiusSq; positivity
  have j := mul_le_mul_of_nonneg_right b_bounds.2.le (sq_nonneg (1+radiusSq z))
  linarith only [u,i,j,mul_nonneg r (sub_nonneg.mpr hr.le)]

theorem inside : cpx '' T ⊆ PeriodDisk.patch := by
  rintro _ ⟨z,hz,rfl⟩
  rw [PeriodDisk.patch,Metric.mem_closedBall,dist_zero_right]
  apply le_of_sq_le_sq _ PeriodDisk.radius_pos.le
  rw [radius,PeriodDisk.radius_sq]
  linarith only [bound hz]

theorem weight_eq (z : Plane) : ENNReal.ofReal (weight z) =
    ENNReal.ofReal (4*Real.pi) * ENNReal.ofReal (Disk.den (cpx z)) := by
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4*Real.pi)]
  unfold Disk.den weight
  rw [radius,← mul_div_assoc,mul_one]
  exact congrArg ENNReal.ofReal (by
    rw [← div_div,show 4*Real.pi/Real.pi = 4 from
      mul_div_cancel_right₀ _ Real.pi_pos.ne'])

theorem area_eq (s : Set Plane) :
    (∫⁻ z in s, ENNReal.ofReal (weight z)) =
      ENNReal.ofReal (4*Real.pi)*(∫⁻ z in cpx '' s, ENNReal.ofReal (Disk.den z)) := by
  have h : MeasurePreserving cpx := Complex.volume_preserving_equiv_real_prod.symm
  rw [← h.setLIntegral_comp_emb cpx.measurableEmbedding (fun z => ENNReal.ofReal (Disk.den z)) s]
  simp_rw [weight_eq]
  exact lintegral_const_mul _ (Disk.den_meas.comp cpx.measurable)

theorem to_sector : triangle P Q = T := valid.image.symm.trans image

theorem measurable_T : MeasurableSet T := by
  unfold T radiusSq
  simp only [setOf_and]
  repeat' first | apply MeasurableSet.inter | apply measurableSet_lt | apply measurableSet_le
  all_goals fun_prop

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {ν : Measure X} {p : X → ℂ → X}

theorem base_area (sys : PeriodDisk.BolzaSystole p) (x : X) (h : Disk.Chart ν (p x)) :
    MeasurePreserving (p x ∘ cpx) (area P Q)
      ((ENNReal.ofReal (4*Real.pi) • ν).restrict ((p x ∘ cpx) '' T)) := by
  have m : Measurable (p x ∘ cpx) := h.meas.comp cpx.measurable
  refine ⟨m,?_⟩
  ext s hs
  let A := (p x ∘ cpx) ⁻¹' s ∩ T
  have eq : s ∩ ((p x ∘ cpx) '' T) = p x '' (cpx '' A) := by
    rw [image_image]
    ext y
    constructor
    · rintro ⟨hy,z,hz,rfl⟩
      exact ⟨z,⟨hy,hz⟩,rfl⟩
    · rintro ⟨z,⟨hy,hz⟩,rfl⟩
      exact ⟨hy,z,hz,rfl⟩
  have sub : cpx '' A ⊆ PeriodDisk.patch := (image_mono inter_subset_right).trans inside
  have ma := cpx.measurableEmbedding.measurableSet_image' ((m hs).inter measurable_T)
  rw [Measure.map_apply m hs,area,withDensity_apply _ (m hs),Measure.restrict_restrict (m hs),
    to_sector,area_eq,Measure.restrict_apply hs,Measure.smul_apply,smul_eq_mul,eq,
    h.area _ ma (sub.trans PeriodDisk.patch_small) ((sys.embedded x).mono sub)]

#print axioms base_area
end
end Bolza.Triangle
