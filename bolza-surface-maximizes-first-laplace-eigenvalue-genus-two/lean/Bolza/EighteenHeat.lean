import EighteenHeatDisk

/-! Hyperbolic polar integration in probability area units. -/
namespace Bolza.Thermal.Geom
open Real Metric Set MeasureTheory Bolza.Disk
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

def B (r : ℝ) := (cosh r - 1)/(cosh r + 1)

theorem b_nonneg (r : ℝ) : 0 ≤ B r :=
  div_nonneg (sub_nonneg.mpr (one_le_cosh _)) (by positivity)

theorem b_lt (r : ℝ) : B r < 1 :=
  (div_lt_one (by positivity)).mpr (by linarith)

theorem cover_iff {r : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : z ∈ U) :
    z ∈ patch (B r) ↔ d z ≤ r := by
  rw [patch,mem_closedBall,dist_zero_right,Real.le_sqrt (norm_nonneg _) (b_nonneg r),
    B,le_div_iff₀ (by positivity)]
  have eq : d z ≤ r ↔ cosh (d z) ≤ cosh r := by
    rw [cosh_le_cosh,abs_of_nonneg (formula hz).1,abs_of_nonneg hr]
  rw [eq,
    (formula hz).2.1,div_le_iff₀ (pos hz)]
  constructor <;> intro h <;> linarith only [h]

theorem inverse {r : ℝ} (hr : 0 ≤ r) : rad (B r) = r := by
  let z := (√(B r) : ℂ)
  have n : ‖z‖^2 = B r := by
    simp only [z,Complex.norm_real,Real.norm_eq_abs,sq_abs,sq_sqrt (b_nonneg r)]
  have u : z ∈ U := by
    rw [U,mem_ball,dist_zero_right]
    exact (sq_lt_one_iff₀ (norm_nonneg _)).mp (n.trans_lt (b_lt _))
  have a : cosh (d z) = cosh r := by
    rw [(formula u).2.1,div_eq_iff (pos u).ne',n,B]
    have h : 0 < cosh r + 1 := by positivity
    field_simp
    ring
  have step : d z = r := by
    have l := cosh_le_cosh.mp a.le
    have h := cosh_le_cosh.mp a.ge
    rw [abs_of_nonneg (formula u).1,abs_of_nonneg hr] at l h
    exact le_antisymm l h
  simpa only [d,n] using step

theorem rad_cont : ContinuousOn rad (Iio 1) := by
  have den (x : ℝ) (hx : x ∈ Iio (1:ℝ)) : 0 < 1 - √x :=
    sub_pos.mpr ((Real.sqrt_lt' one_pos).mpr (by simpa using hx))
  unfold rad
  exact ContinuousOn.log (ContinuousOn.div (by fun_prop) (by fun_prop)
    (fun x hx => (den x hx).ne')) (fun x hx => (div_pos (by positivity) (den x hx)).ne')

def wt (f : ℝ → ℝ) (z : ℂ) := den z * f (d z)

theorem wt_cont {f : ℝ → ℝ} (hf : Continuous f) : ContinuousOn (wt f) U :=
  den_cont.mul (hf.comp_continuousOn (rad_cont.comp (continuous_norm.pow 2).continuousOn
    (fun _ hz => sub_pos.mp (pos hz))))

private theorem b_deriv (r : ℝ) :
    HasDerivAt B (2*sinh r/(cosh r+1)^2) r := by
  have h := hasDerivAt_cosh r
  convert (h.sub_const 1).div (h.add_const 1) (by positivity) using 1
  ring

theorem polar {r : ℝ} (hr : 0 ≤ r) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ z in patch (B r), wt f z) = (∫ t in (0:ℝ)..r, f t * sinh t) / 2 := by
  let g := fun x : ℝ => f (rad x) / (1-x)^2
  have gc : ContinuousOn g (B '' uIcc 0 r) := by
    have h : ContinuousOn g (Iio 1) := (hf.comp_continuousOn rad_cont).div (by fun_prop)
      (fun x hx => pow_ne_zero _ (sub_pos.mpr (show x < 1 from hx)).ne')
    apply h.mono
    rintro _ ⟨s,_,rfl⟩
    exact b_lt s
  have sub := intervalIntegral.integral_comp_mul_deriv' (fun r _ => b_deriv r)
    (ContinuousOn.div (by fun_prop) (by fun_prop) (by intros; positivity)) gc
  rw [show B 0 = 0 by simp [B]] at sub
  rw [patch,Disk.polar (b_nonneg r) (b_lt r) (wt_cont hf),← intervalIntegral.integral_const_mul]
  calc
    _ = ∫ t in (0:ℝ)..(B r), g t := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le (b_nonneg r)] at ht
        simpa only [wt,d,mul_one,average_one,g] using
          average_den (fun s => f (rad s)) (fun _ => 1) t ht.1
    _ = _ := by
        rw [← sub,← intervalIntegral.integral_div]
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hr] at ht
        simp only [Function.comp_apply,g,inverse ht.1]
        have eq : 1-B t = 2/(cosh t + 1) := by
          unfold B
          have h : 0 < cosh t + 1 := by positivity
          field_simp
          ring
        rw [eq]
        have h : 0 < cosh t + 1 := by positivity
        field_simp
        ring

#print axioms polar
end
end Bolza.Thermal.Geom

/-! Every tile projects injectively to the same small disk when its center
is a lift of the chosen basepoint. This avoids postulating an invariant
measure or a separate area formula about each lift. -/
namespace Bolza.Thermal.Geom
open Real Metric Set MeasureTheory Filter Bolza.Disk Bolza.PeriodDisk
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

theorem zeroU : (0:ℂ) ∈ U := mem_ball_self one_pos

theorem zero_tile : tile 0 = Disk.patch (B 1.5285) := by
  ext z
  constructor
  · intro h
    exact (cover_iff (by norm_num) h.1).mpr ((central h.1).mp h)
  · intro h
    have u := Disk.patch_small (b_lt _) h
    exact (central u).mpr ((cover_iff (by norm_num) u).mp h)

theorem tile_sub {a : ℂ} (ha : a ∈ U) {r : ℝ} (h : d a + 1.5285 ≤ r) :
    tile a ⊆ Disk.patch (B r) := by
  intro z hz
  have hr : 0 ≤ r := by linarith only [(formula ha).1,h]
  exact (cover_iff hr hz.1).mpr ((near ha hz).trans h)

theorem meas (a : ℂ) : MeasurableSet (tile a) := by
  apply MeasurableSet.inter (show MeasurableSet U from measurableSet_ball)
  exact measurableSet_le (show Measurable (coshDist a) by unfold coshDist; fun_prop)
    measurable_const

theorem tile_int {a : ℂ} (ha : a ∈ U) : IntegrableOn den (tile a) := by
  apply IntegrableOn.mono_set _ (tile_sub ha le_rfl)
  exact (den_cont.mono (Disk.patch_small (b_lt _))).integrableOn_compact (isCompact_closedBall _ _)

theorem size : (∫ z in tile 0, den z) = (cosh 1.5285 - 1)/2 := by
  have i := polar (by norm_num : (0:ℝ) ≤ 1.5285) (f := fun _ => 1) continuous_const
  have eq : (∫ t in (0:ℝ)..1.5285, sinh t) = cosh 1.5285 - 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_cosh x) (continuous_sinh.intervalIntegrable _ _),cosh_zero]
  rw [zero_tile]
  simpa only [wt,mul_one,one_mul,eq] using i

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {ν : Measure X} {p : X → ℂ → X} {x : X} {a : ℂ}

theorem lifted_area (sys : BolzaSystole p) (mov : Tube.ChangeCenter p)
    (chart : Disk.Chart ν (p x)) (ha : a ∈ U) (lift : p x a = x) :
    (∫ z in tile a, den z) = (cosh 1.5285 - 1)/2 := by
  obtain ⟨r,hr,h⟩ := mov x a ha
  rw [lift] at h
  have hp (z : ℂ) (hz : z ∈ U) : p x (Tube.shift a r z) = p x z := h _ hz
  have e {z : ℂ} (hz : z ∈ U) : Tube.shift a r z ∈ tile 0 ↔ z ∈ tile a := by
    simp only [tile,mem_setOf_eq,(show Tube.shift a r z ∈ U from Tube.shift_ball ha hr hz),hz,true_and,
      Tube.shift_dist ha hr hz]
  have inj : InjOn (p x) (tile a) := by
    intro z hz w hw eq
    apply (Tube.shift_bij ha hr).injOn hz.1 hw.1
    apply injective sys x ((e hz.1).mpr hz) ((e hw.1).mpr hw)
    rw [hp z hz.1,hp w hw.1,eq]
  have eq : p x '' tile a = p x '' tile 0 := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨_,(e hz.1).mpr hz,hp _ hz.1⟩
    · rintro ⟨w,hw,rfl⟩
      obtain ⟨z,hz,rfl⟩ := (Tube.shift_bij ha hr).surjOn hw.1
      exact ⟨z,(e hz).mp hw,(hp _ hz).symm⟩
  have area {b : ℂ} (hb : b ∈ U) (i : InjOn (p x) (tile b)) :
      (∫ z in tile b, den z) = ν.real (p x '' tile b) := by
    rw [Measure.real,chart.area _ (meas b) (fun _ h => h.1) i]
    exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _ => by
      change 0 ≤ den _
      unfold den
      positivity)) (tile_int hb).1
  rw [area ha inj,eq,← area zeroU (injective sys x),size]

#print axioms lifted_area
end
end Bolza.Thermal.Geom

namespace Bolza.Thermal.Geom
open Real Metric Set MeasureTheory Filter Bolza.Disk Bolza.PeriodDisk
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 13000

def shell (f : ℝ → ℝ) (s : ℝ) := f (max 0 (s - 4.5855))

theorem shell_cont {f : ℝ → ℝ} (cf : Continuous f) : Continuous (shell f) := by
  unfold shell
  fun_prop

theorem cap {f : ℝ → ℝ} (cf : Continuous f) (nf : ∀ y, 0 ≤ y → 0 ≤ f y)
    (it : IntegrableOn (tail f) (Ioi (0:ℝ))) {r : ℝ} (hr : 4.5855 ≤ r) :
    (∫ z in Disk.patch (B r), wt (shell f) z) ≤
      (radial f + f 0 * (cosh 1.5285 - 1))/2 := by
  have c : Continuous (fun x => shell f x * sinh x) := (shell_cont cf).mul continuous_sinh
  have p : (∫ t in (0:ℝ)..4.5855, shell f t * sinh t) =
      f 0 * (cosh 4.5855 - 1) := by
    have s : (∫ t in (0:ℝ)..4.5855, sinh t) = cosh 4.5855 - 1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hasDerivAt_cosh x) (continuous_sinh.intervalIntegrable _ _),cosh_zero]
    rw [← s,← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 4.5855)] at ht
    change shell f t * sinh t = f 0 * sinh t
    rw [shell,max_eq_left (sub_nonpos.mpr ht.2)]
  have q : (∫ t in (4.5855:ℝ)..r, shell f t * sinh t) ≤
      ∫ y in Ioi (0:ℝ), tail f y := by
    calc
      _ = ∫ t in (4.5855:ℝ)..r, tail f (t-4.5855) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hr] at ht
        change shell f t * sinh t = tail f (t-4.5855)
        rw [shell,max_eq_right (sub_nonneg.mpr ht.1),tail,
          show 4.5855 + (t - 4.5855) = t by ring]
      _ ≤ _ := by
        rw [intervalIntegral.integral_comp_sub_right,sub_self,
          intervalIntegral.integral_of_le (sub_nonneg.mpr hr)]
        apply setIntegral_mono_set it _ (Eventually.of_forall fun _ h => h.1)
        filter_upwards [ae_restrict_mem (show MeasurableSet (Ioi (0:ℝ)) from measurableSet_Ioi)] with t ht
        have h : 0 < t := ht
        exact mul_nonneg (nf t h.le) (sinh_nonneg_iff.mpr (by linarith only [h]))
  rw [polar (show 0 ≤ r by linarith only [hr]) (shell_cont cf),
      ← intervalIntegral.integral_add_adjacent_intervals (b := 4.5855)
        (c.intervalIntegrable _ _) (c.intervalIntegrable _ _),p,radial]
  linarith only [q]

theorem shell_center {f : ℝ → ℝ} :
    (∫ z in tile 0, wt (shell f) z) = f 0 * ((cosh 1.5285 - 1)/2) := by
  rw [← size,← integral_const_mul]
  apply setIntegral_congr_fun (meas 0)
  intro z hz
  rw [wt,shell,max_eq_left (show d z - 4.5855 ≤ 0 by
    linarith only [(central hz.1).mp hz]),mul_comm]

#print axioms cap
end
end Bolza.Thermal.Geom

namespace Bolza.Thermal.Geom
open Real Metric Set MeasureTheory Filter Bolza.Disk Bolza.PeriodDisk
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 13000

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {ν : Measure X} {p : X → ℂ → X} {x : X}

theorem pack {ι : Type} (sys : BolzaSystole p) (mov : Tube.ChangeCenter p)
    (center : p x 0 = x) (chart : Disk.Chart ν (p x))
    (a : ι → ℂ) (inj : Function.Injective a)
    (ha : ∀ j, a j ∈ U) (ne : ∀ j, a j ≠ 0) (lift : ∀ j, p x (a j) = x)
    {f : ℝ → ℝ} (cf : Continuous f) (nf : ∀ y, 0 ≤ y → 0 ≤ f y)
    (bound : ∀ y d, 0 ≤ y → 3.057+y ≤ d → kernel d ≤ f y)
    (it : IntegrableOn (tail f) (Ioi (0:ℝ))) (s : Finset ι) :
    4*π * (∑ j ∈ s, kernel (d (a j))) ≤ 4*π / (cosh 1.5285 - 1) * radial f := by
  classical
  let r := 4.5855 + ∑ j ∈ s, d (a j)
  have hr : 4.5855 ≤ r :=
    le_add_of_nonneg_right (Finset.sum_nonneg (fun j _ => (formula (ha j)).1))
  have sub (j : ι) (hj : j ∈ s) : tile (a j) ⊆ Disk.patch (B r) := by
    apply tile_sub (ha j)
    have h : d (a j) ≤ ∑ k ∈ s, d (a k) := Finset.single_le_sum
      (f := fun k => d (a k)) (fun k _ => (formula (ha k)).1) hj
    unfold r
    linarith only [h]
  let V := ⋃ j ∈ s, tile (a j)
  have vm : MeasurableSet V := MeasurableSet.biUnion s.countable_toSet
    (fun j _ => meas (a j))
  have vd : Disjoint (tile 0) V := by
    apply Set.disjoint_iUnion_right.mpr
    intro j
    apply Set.disjoint_iUnion_right.mpr
    intro _
    exact distinct sys mov zeroU (ha j) (ne j).symm (center.trans (lift j).symm)
  have vs : V ⊆ Disk.patch (B r) := iUnion₂_subset sub
  have cs : tile 0 ⊆ Disk.patch (B r) := by
    apply tile_sub zeroU
    have e : d 0 = 0 := by simp [d,rad]
    linarith only [hr,e]
  have hi : IntegrableOn (wt (shell f)) (Disk.patch (B r)) :=
    ((wt_cont (shell_cont cf)).mono (Disk.patch_small (b_lt _))).integrableOn_compact
      (isCompact_closedBall _ _)
  have nn : ∀ z, 0 ≤ wt (shell f) z := fun z =>
    mul_nonneg (by unfold den; positivity) (nf _ (le_max_left _ _))
  have h := setIntegral_mono_set (s := tile 0 ∪ V) hi (Eventually.of_forall nn)
    (Eventually.of_forall fun _ hx => union_subset cs vs hx)
  rw [setIntegral_union vd vm (hi.mono_set cs) (hi.mono_set vs),shell_center] at h
  unfold V at h
  rw [integral_finset_biUnion s (s := fun j => tile (a j)) (fun j _ => meas (a j)) (fun i _ j _ ij =>
    distinct sys mov (ha i) (ha j) (inj.ne ij) ((lift i).trans (lift j).symm))
    (fun j hj => hi.mono_set (sub j hj))] at h
  have sm : (∑ j ∈ s, kernel (d (a j))) * ((cosh 1.5285-1)/2) ≤
      ∑ j ∈ s, ∫ z in tile (a j), wt (shell f) z := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    rw [← lifted_area sys mov chart (ha j) (lift j),← integral_const_mul]
    apply setIntegral_mono_on ((tile_int (ha j)).const_mul (kernel (d (a j)))) (hi.mono_set (sub j hj)) (meas (a j))
    intro z hz
    have dl := far sys zeroU (ha j) (ne j).symm (center.trans (lift j).symm)
    rw [origin (ha j),cosh_lt_cosh,abs_of_nonneg (formula (ha j)).1,
        abs_of_pos (by norm_num : (0:ℝ)<3.057)] at dl
    change kernel (d (a j)) * den z ≤ wt (shell f) z
    rw [wt,mul_comm (den z),shell]
    apply mul_le_mul_of_nonneg_right _ (by unfold den; positivity)
    apply bound _ _ (le_max_left _ _)
    rw [add_comm,← le_sub_iff_add_le,max_le_iff]
    constructor <;> linarith only [dl,near (ha j) hz]
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith only [coshI.1]),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [sm,h,cap cf nf it hr]

#print axioms pack
end
end Bolza.Thermal.Geom


/-! # Heat trace on a centered universal disk

The two analytic inputs are the integrated spectral trace at heat time 7/20
and the pointwise periodization over the nonzero lifts of the basepoint.
The diagonal K uses probability area, so each universal kernel is weighted
by the surface area 4π. The classical hyperbolic plane Plancherel identity
supplies the zero-length term. Disk packing and all subsequent upper
bounds are conclusions. -/
namespace Bolza.Thermal
open Real Metric Set MeasureTheory Geom
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 13000

variable {X : Type} [MeasurableSpace X]

/-- K is the diagonal of the heat kernel for the probability measure.
The constant eigenfunction contributes 1 to its integral. -/
def DiskTrace (ν : Measure X) (p : X → ℂ → X) (lam : ℕ → ℝ) : Prop :=
  ∃ K : X → ℝ, Integrable K ν ∧
    HasSum (fun i => heat (lam i)) ((∫ x, K x ∂ν) - 1) ∧
    ∀ x, HasSum (fun z : {z : ℂ // z ∈ U ∧ z ≠ 0 ∧ p x z = x} =>
      4*π * kernel (d z.val)) (K x - diagonal)

namespace DiskTrace
variable [TopologicalSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {p : X → ℂ → X} {lam : ℕ → ℝ}
    (h : DiskTrace ν p lam) (sys : PeriodDisk.BolzaSystole p)
    (mov : Tube.ChangeCenter p) (centered : ∀ x, p x 0 = x)
    (charts : ∀ x, Disk.Chart ν (p x))
include h sys mov centered charts

theorem packed : Packed lam := by
  obtain ⟨K,hi,spectrum,periodize⟩ := h
  intro f cf nf bound it s
  rw [← diagonal_eq]
  have pt : ∀ x, K x ≤ diagonal + 4*π / (cosh 1.5285 - 1) * radial f := by
    intro x
    have he := periodize x
    rw [add_comm,← sub_le_iff_le_add]
    apply hasSum_le_of_sum_le he
    intro t
    rw [← Finset.mul_sum]
    exact pack sys mov (centered x) (charts x) (fun z : {z : ℂ // z ∈ U ∧ z ≠ 0 ∧ p x z = x} => z.val)
      Subtype.val_injective (fun j => j.property.1)
      (fun j => j.property.2.1) (fun j => j.property.2.2)
      cf nf bound it t
  have c := integral_mono hi (integrable_const _) pt
  rw [integral_const,measureReal_univ_eq_one,one_smul] at c
  have u := sum_le_hasSum s (fun i _ => show 0 ≤ heat (lam i) from (exp_pos _).le) spectrum
  linarith only [u,c]

theorem estimate (s : Finset ℕ) :
    1 + ∑ i ∈ s, heat (lam i) ≤ 2.6209 :=
  (h.packed sys mov centered charts).estimate s

theorem budget : Budget lam :=
  (h.packed sys mov centered charts).budget

#print axioms packed
#print axioms budget
end DiskTrace
end
end Bolza.Thermal
