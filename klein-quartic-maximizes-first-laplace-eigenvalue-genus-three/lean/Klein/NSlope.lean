import NUniform
import CSSmooth

/-! # Slope and gradient
On a uniformized surface, Lipschitz functions are the locally Lipschitz functions
of the plane, and wherever such a function is differentiable its pointwise
Lipschitz constant is the hyperbolic length of its gradient. -/
namespace Klein.Fuchs
open MeasureTheory Set Topology Filter Metric
open scoped ENNReal NNReal
open Primitive Primitive.Lifted Darts.Project Pants.Weave.Paving
open Spline.Axis (time)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

/-- A locally Lipschitz function on a compact metric space is Lipschitz. -/
theorem lipschitz_of_compact {X : Type*} [MetricSpace X] [CompactSpace X] {f : X → ℝ} (h : LocallyLipschitz f) :
    ∃ K, LipschitzWith K f := by
  have cf := h.continuous
  choose K t ht hl using h
  obtain ⟨s,hs⟩ := isCompact_univ.elim_nhds_subcover (fun x => interior (t x)) fun x _ => interior_mem_nhds.mpr (ht x)
  obtain ⟨δ,hδ,L⟩ := lebesgue_number_lemma_of_metric (c := fun x : s => interior (t x.val)) isCompact_univ
    (fun _ => isOpen_interior) (fun x hx => by
      obtain ⟨y,hy,m⟩ := mem_iUnion₂.mp (hs.2 hx)
      exact mem_iUnion.mpr ⟨⟨y,hy⟩,m⟩)
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn cf.continuousOn
  let A : ℝ := (∑ x ∈ s, (K x:ℝ))+2*|M|/δ
  have hA : 0 ≤ A := by positivity
  refine ⟨⟨A,hA⟩,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  change dist (f x) (f y) ≤ A*dist x y
  by_cases d : dist x y < δ
  · obtain ⟨z,hz⟩ := L x (mem_univ x)
    have := (hl z.val).dist_le_mul x (interior_subset (hz (mem_ball_self hδ))) y
      (interior_subset (hz (by rwa [mem_ball,dist_comm])))
    refine this.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    have one := Finset.single_le_sum (f := fun x => (K x:ℝ)) (fun x _ => (K x).coe_nonneg) z.property
    have two : 0 ≤ 2*|M|/δ := by positivity
    change (K z.val:ℝ) ≤ _
    simp only [A]; linarith
  · have fx := (hM x (mem_univ x)).trans (le_abs_self M)
    have fy := (hM y (mem_univ y)).trans (le_abs_self M)
    rw [not_lt] at d
    have two : 2*|M| ≤ 2*|M|/δ*dist x y := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
      exact mul_le_mul_of_nonneg_left d (by positivity)
    have one : 0 ≤ (∑ x ∈ s, (K x:ℝ))*dist x y := by positivity
    calc dist (f x) (f y) ≤ ‖f x‖+‖f y‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
      _ ≤ 2*|M| := by linarith
      _ ≤ _ := by simp only [A]; rw [add_mul]; linarith

namespace Uniform
variable {Y : Type} [MetricSpace Y] {S : SurfaceGroup} {l : ℕ → ℝ} (e : Uniform Y S)

theorem half_lower (p q : V) (h : dist (Half.half S p) (Half.half S q) ≤ 1) :
    dist p q ≤ 8*time p^2*dist (Half.half S p) (Half.half S q) := by
  have c : Real.cosh (dist (Half.half S p) (Half.half S q)) = time p*time q-Lifted.dot p q := by
    rw [Half.half_cosh,lor_diff]
  have d0 : 0 ≤ dist (Half.half S p) (Half.half S q) := dist_nonneg
  generalize dist (Half.half S p) (Half.half S q) = d at c d0 h ⊢
  have s : Real.cosh d-1 ≤ 2*d^2 := by
    have := Real.cosh_two_mul (d/2)
    rw [mul_div_cancel₀ d two_ne_zero,Real.cosh_sq] at this
    have a := Half.sinh_small (t := d/2) (by linarith) (by linarith)
    have b : 0 ≤ Real.sinh (d/2) := Real.sinh_nonneg_iff.mpr (by linarith)
    nlinarith
  have s0 : 0 ≤ Real.cosh d-1 := by linarith [Real.one_le_cosh d]
  have a := time_square p
  have b := time_square q
  have tp := time_ge p
  have tq := time_ge q
  simp only [Lifted.dot] at c
  -- the Euclidean length of the difference
  let ρ := √((p.1-q.1)^2+(p.2-q.2)^2)
  let m := √(p.1^2+p.2^2)
  have hρ : ρ^2 = (p.1-q.1)^2+(p.2-q.2)^2 := Real.sq_sqrt (by positivity)
  have hm : m^2 = p.1^2+p.2^2 := Real.sq_sqrt (by positivity)
  have r0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have m0 : 0 ≤ m := Real.sqrt_nonneg _
  have cs : |p.1*(p.1-q.1)+p.2*(p.2-q.2)| ≤ m*ρ := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,hρ,hm]
    nlinarith [sq_nonneg (p.1*(p.2-q.2)-p.2*(p.1-q.1))]
  set E := Real.cosh d-1
  have t1 : time p*(time p-time q) = (p.1*(p.1-q.1)+p.2*(p.2-q.2))-E := by
    simp only [E]; nlinarith
  have t2 : ρ^2 = 2*E+(time p-time q)^2 := by
    simp only [E]; rw [hρ]; nlinarith
  have t3 : time p*|time p-time q| ≤ m*ρ+E := by
    rw [←abs_of_pos (show 0 < time p by linarith),←abs_mul,abs_of_pos (show 0 < time p by linarith),t1]
    exact (abs_sub _ _).trans (add_le_add cs (abs_of_nonneg s0).le)
  have t4 : ρ ≤ 2*d+|time p-time q| := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [t2,←sq_abs (time p-time q)]
    nlinarith [mul_nonneg d0 (abs_nonneg (time p-time q))]
  have t5 : (time p-m)*(time p+m) = 1 := by nlinarith
  have mt : m ≤ time p := by nlinarith
  have t6 : (time p-m)*ρ ≤ time p*(2*d)+2*d^2 := by nlinarith
  have t7 : ρ ≤ (time p+m)*(time p*(2*d)+2*d^2) := by
    calc ρ = (time p+m)*((time p-m)*ρ) := by linear_combination -ρ*t5
      _ ≤ _ := mul_le_mul_of_nonneg_left t6 (by linarith)
  have dd : d^2 ≤ d := by nlinarith
  have t8 : ρ ≤ 8*time p^2*d := by
    refine t7.trans ?_
    calc _ ≤ (2*time p)*(time p*(2*d)+2*(time p*d)) :=
          mul_le_mul (by linarith) (by nlinarith) (by positivity) (by linarith)
      _ = _ := by ring
  refine le_trans ?_ t8
  refine max_le ?_ ?_ <;> rw [Real.dist_eq] <;> refine Real.abs_le_sqrt ?_
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

theorem cover_local (p : V) : ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ r ∈ U,
    dist (e.cover q) (e.cover r) ≤ 2*dist q r ∧ dist q r ≤ 32*time p^2*dist (e.cover q) (e.cover r) := by
  obtain ⟨N,oN,hp,k⟩ := e.isometric p
  have c1 : ∀ᶠ q in 𝓝 p, dist (Half.half S q) (Half.half S p) < 1/2 :=
    (Half.half S).continuous.continuousAt.eventually (ball_mem_nhds _ (by norm_num))
  have c2 : ∀ᶠ q in 𝓝 p, time q < 2*time p :=
    SurfaceGroup.time_cont.continuousAt.eventually (gt_mem_nhds (by linarith [time_ge p]))
  refine ⟨_,(oN.mem_nhds hp |> fun h => inter_mem h (inter_mem c1 c2)),?_⟩
  rintro q ⟨hq,q1,q2⟩ r ⟨hr,r1,_⟩
  rw [k q hq r hr]
  refine ⟨by simpa using half_lipschitz.dist_le_mul q r,?_⟩
  have q1' : dist (Half.half S q) (Half.half S p) < 1/2 := q1
  have r1' : dist (Half.half S r) (Half.half S p) < 1/2 := r1
  have q2' : time q < 2*time p := q2
  have t := dist_triangle_right (Half.half S q) (Half.half S r) (Half.half S p)
  refine (half_lower q r (by linarith)).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
  nlinarith [time_ge q]

theorem tame_of_lipschitz {f : Y → ℝ} {K : ℝ≥0} (h : LipschitzWith K f) : Tame S (f ∘ e.map) := by
  intro p
  obtain ⟨U,hU,k⟩ := e.cover_local p
  refine ⟨K*2,U,hU,LipschitzOnWith.of_dist_le_mul fun q hq r hr => ?_⟩
  refine (h.dist_le_mul (e.cover q) (e.cover r)).trans ?_
  rw [NNReal.coe_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (k q hq r hr).1 K.coe_nonneg

theorem lipschitz_of_tame (h : Closed S) {f : Y → ℝ} (hf : Tame S (f ∘ e.map)) : ∃ K, LipschitzWith K f := by
  haveI : CompactSpace Y := haveI := h.compactSpace; (e.homeo h).compactSpace
  refine lipschitz_of_compact fun y => ?_
  obtain ⟨x,rfl⟩ := e.bijective.2 y
  obtain ⟨p,rfl⟩ := S.project_onto x
  obtain ⟨U,hU,k⟩ := e.cover_local p
  obtain ⟨K,W,hW,L⟩ := hf p
  refine ⟨K*⟨32*time p^2,by positivity⟩,e.cover '' (U ∩ W),(e.cover_open h).image_mem_nhds (inter_mem hU hW),
    LipschitzOnWith.of_dist_le_mul ?_⟩
  rintro _ ⟨q,⟨hq,wq⟩,rfl⟩ _ ⟨r,⟨hr,wr⟩,rfl⟩
  refine (L.dist_le_mul q wq r wr).trans ?_
  rw [NNReal.coe_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (k q hq r hr).2 K.coe_nonneg

/-! ### Normal coordinates -/

/-- `sinh r / r`. -/
def sinhc (r : ℝ) : ℝ := if r = 0 then 1 else Real.sinh r/r

theorem sinhc_mul (r : ℝ) : sinhc r*r = Real.sinh r := by
  unfold sinhc; split_ifs with h
  · rw [h]; simp
  · field_simp

theorem sinhc_pos (r : ℝ) (h : 0 ≤ r) : 0 < sinhc r := by
  unfold sinhc; split_ifs with k
  · exact one_pos
  · have : 0 < r := lt_of_le_of_ne h (Ne.symm k)
    exact div_pos (Real.sinh_pos_iff.mpr this) this

theorem sinhc_cont : ContinuousAt sinhc 0 := by
  have d := (Real.hasDerivAt_sinh 0)
  rw [Real.cosh_zero,hasDerivAt_iff_tendsto_slope] at d
  rw [←continuousWithinAt_compl_self,ContinuousWithinAt]
  have o : sinhc 0 = 1 := if_pos rfl
  rw [o]
  refine d.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : r ≠ 0 := hr
  rw [slope_def_field,sinhc,if_neg hr']; simp

/-- Hyperboloid coordinates of the point at distance `‖v‖` in the direction `v`. -/
def spread (v : ℂ) : V := (sinhc ‖v‖*v.re,sinhc ‖v‖*v.im)

theorem norm_parts (v : ℂ) : v.re^2+v.im^2 = ‖v‖^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring

theorem time_spread (v : ℂ) : time (spread v) = Real.cosh ‖v‖ := by
  have : 1+(spread v).1^2+(spread v).2^2 = Real.cosh ‖v‖^2 := by
    rw [Real.cosh_sq,←sinhc_mul]; simp only [spread]; linear_combination sinhc ‖v‖^2*norm_parts v
  rw [time,this]; exact Real.sqrt_sq (Real.cosh_pos _).le

theorem spread_zero : spread 0 = 0 := by simp [spread]

theorem spread_onto (w : V) : ∃ v, spread v = w := by
  let m := √(w.1^2+w.2^2)
  have hm : m^2 = w.1^2+w.2^2 := Real.sq_sqrt (by positivity)
  have m0 : 0 ≤ m := Real.sqrt_nonneg _
  by_cases z : m = 0
  · rw [z] at hm
    have a : w.1 = 0 := by nlinarith [sq_nonneg w.1,sq_nonneg w.2]
    have b : w.2 = 0 := by nlinarith [sq_nonneg w.1,sq_nonneg w.2]
    exact ⟨0,by rw [spread_zero]; exact (Prod.ext a b).symm⟩
  · have mp : 0 < m := lt_of_le_of_ne m0 (Ne.symm z)
    let ρ := Real.arsinh m
    have rp : 0 < ρ := Real.arsinh_pos_iff.mpr mp
    let v : ℂ := ⟨ρ/m*w.1,ρ/m*w.2⟩
    have n : ‖v‖ = ρ := by
      have := norm_parts v
      have k : (ρ/m*w.1)^2+(ρ/m*w.2)^2 = ρ^2 := by
        rw [mul_pow,mul_pow,←mul_add,←hm,div_pow,div_mul_cancel₀ _ (by positivity)]
      exact (sq_eq_sq₀ (norm_nonneg _) rp.le).mp (this.symm.trans k)
    have s : sinhc ρ*(ρ/m) = 1 := by
      rw [←mul_div_assoc,sinhc_mul,Real.sinh_arsinh,div_self z]
    refine ⟨v,Prod.ext ?_ ?_⟩
    · change sinhc ‖v‖*(ρ/m*w.1) = w.1; rw [n,←mul_assoc,s,one_mul]
    · change sinhc ‖v‖*(ρ/m*w.2) = w.2; rw [n,←mul_assoc,s,one_mul]

theorem spread_deriv : HasFDerivAt spread (Complex.equivRealProdCLM : ℂ →L[ℝ] V) 0 := by
  have c : Tendsto (fun v : ℂ => sinhc ‖v‖) (𝓝 0) (𝓝 1) := by
    have a : Tendsto (fun v : ℂ => ‖v‖) (𝓝 0) (𝓝 0) := by simpa using (continuous_norm (E := ℂ)).tendsto 0
    have o : sinhc 0 = 1 := if_pos rfl
    have := sinhc_cont.tendsto; rw [o] at this
    exact this.comp a
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have e : (fun v : ℂ => spread (0+v)-spread 0-(Complex.equivRealProdCLM : ℂ →L[ℝ] V) v) =
      fun v => (sinhc ‖v‖-1) • (Complex.equivRealProdCLM v) := by
    funext v; rw [zero_add,spread_zero,sub_zero]
    ext <;> simp [spread] <;> ring
  rw [e]
  have one : (fun v : ℂ => sinhc ‖v‖-1) =o[𝓝 0] fun _ => (1:ℝ) := by
    rw [Asymptotics.isLittleO_one_iff]; simpa using c.sub_const 1
  have two : (fun v : ℂ => Complex.equivRealProdCLM v) =O[𝓝 0] fun v => v :=
    (Complex.equivRealProdCLM : ℂ →L[ℝ] V).isBigO_id _
  simpa using one.smul_isBigO two

theorem spread_cont : ContinuousAt spread 0 := spread_deriv.continuousAt

/-- The Euclidean length of a covector at the origin. -/
theorem norm_flat (L : Covector) : ‖L.comp (Complex.equivRealProdCLM : ℂ →L[ℝ] V)‖^2 = cometric 0 L L := by
  have c : cometric 0 L L = L (1,0)^2+L (0,1)^2 := by simp [cometric]; ring
  rw [c]
  let D := L.comp (Complex.equivRealProdCLM : ℂ →L[ℝ] V)
  have val (v : ℂ) : D v = v.re*L (1,0)+v.im*L (0,1) := covector_apply L (v.re,v.im)
  let m := √(L (1,0)^2+L (0,1)^2)
  have hm : m^2 = L (1,0)^2+L (0,1)^2 := Real.sq_sqrt (by positivity)
  have m0 : 0 ≤ m := Real.sqrt_nonneg _
  have up : ‖D‖ ≤ m := by
    refine D.opNorm_le_bound m0 fun v => ?_
    rw [val,Real.norm_eq_abs]
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,hm,←norm_parts]
    nlinarith [sq_nonneg (v.re*L (0,1)-v.im*L (1,0))]
  have lo : m ≤ ‖D‖ := by
    by_cases z : m = 0
    · rw [z]; exact norm_nonneg _
    have k := D.le_opNorm ⟨L (1,0),L (0,1)⟩
    have n : ‖(⟨L (1,0),L (0,1)⟩:ℂ)‖ = m := by
      refine (sq_eq_sq₀ (norm_nonneg _) m0).mp ?_
      rw [←norm_parts,hm]
    rw [val,n,Real.norm_eq_abs] at k
    have mp : 0 < m := lt_of_le_of_ne m0 (Ne.symm z)
    refine le_of_mul_le_mul_right ?_ mp
    refine le_trans ?_ k
    refine le_trans (le_of_eq ?_) (le_abs_self _)
    change m*m = L (1,0)*L (1,0)+L (0,1)*L (0,1); nlinarith
  rw [le_antisymm up lo,hm]

/-- The motion carrying the origin of the chart to `p`. -/
def bring (S : SurfaceGroup) (p : V) : Motion :=
  motionOf ((carry_lorentz (S.plane p).property).trans (S.F_lorentz (Homology.origin S)).symm)

theorem bring_plane (G : Loops S l) (p w : V) : (S.plane (Riemann.shift G.chart (bring S p) w)).val =
    carry (S.plane p).val (time w,w) := by
  have a : S.plane (S.plane.symm ⟨carry (S.plane p).val (time w,w),carry_time (S.plane p).property (SurfaceGroup.time_upper w)⟩) =
    ⟨carry (S.plane p).val (time w,w),carry_time (S.plane p).property (SurfaceGroup.time_upper w)⟩ := S.plane.apply_symm_apply _
  exact congrArg Subtype.val a

theorem time_zero : time (0:V) = 1 := by simp [time]

theorem bring_zero (G : Loops S l) (p : V) : Riemann.shift G.chart (bring S p) 0 = p := by
  apply S.plane.injective
  apply Subtype.ext
  rw [bring_plane,time_zero]; exact carry_base

theorem bring_onto (G : Loops S l) (p q : V) : ∃ w, Riemann.shift G.chart (bring S p) w = q := by
  let z := (carryEquiv (S.plane p).property).symm (S.plane q).val
  have hz : upper z := ((carry_lorentz (S.plane p).property).symm.time _).mpr (S.plane q).property
  refine ⟨z.2,S.plane.injective (Subtype.ext ?_)⟩
  rw [bring_plane,Riemann.time_eq hz]
  exact (carryEquiv (S.plane p).property).apply_symm_apply _

theorem bring_lor (G : Loops S l) (p w : V) :
    lor (S.plane (Riemann.shift G.chart (bring S p) w)).val (S.plane p).val = time w := by
  have b : (S.plane p).val = carry (S.plane p).val Lifted.base := carry_base.symm
  rw [bring_plane]
  conv_lhs => rw [show lor (carry (S.plane p).val (time w,w)) (S.plane p).val =
    lor (carry (S.plane p).val (time w,w)) (carry (S.plane p).val Lifted.base) by rw [←b]]
  rw [lor_carry (S.plane p).property]; simp [lor,Lifted.dot,Lifted.base]

def normal (G : Loops S l) (p : V) (v : ℂ) : Y := e.cover (Riemann.shift G.chart (bring S p) (spread v))

theorem radial (h : Closed S) (G : Loops S l) (p : V) :
    Nonempty (Klein.Hexagonal.Radial (e.cover p) (e.normal G p)) := by
  obtain ⟨N,oN,hp,k⟩ := e.isometric p
  have dst (v : ℂ) (hv : Riemann.shift G.chart (bring S p) (spread v) ∈ N) : dist (e.normal G p v) (e.cover p) = ‖v‖ := by
    rw [normal,k _ hv p hp]
    have : Real.cosh (dist (Half.half S (Riemann.shift G.chart (bring S p) (spread v))) (Half.half S p)) = Real.cosh ‖v‖ := by
      rw [Half.half_cosh,bring_lor,time_spread]
    rw [←dist_zero_right v] at this ⊢
    exact Half.dist_of_cosh this
  have c : ContinuousAt (fun v => Riemann.shift G.chart (bring S p) (spread v)) 0 :=
    (Riemann.cont G.chart (bring S p)).continuousAt.comp spread_cont
  have z : Riemann.shift G.chart (bring S p) (spread 0) = p := by rw [spread_zero,bring_zero]
  obtain ⟨r₁,h₁,b₁⟩ := Metric.mem_nhds_iff.mp (c.preimage_mem_nhds (show N ∈ 𝓝 (Riemann.shift G.chart (bring S p) (spread 0)) by
    rw [z]; exact oN.mem_nhds hp))
  obtain ⟨r₂,h₂,b₂⟩ := Metric.mem_nhds_iff.mp ((e.cover_open h).image_mem_nhds (oN.mem_nhds hp))
  refine ⟨⟨by rw [normal,z],min r₁ r₂,lt_min h₁ h₂,fun v hv => ?_,fun y hy => ?_⟩⟩
  · exact dst v (b₁ (by rw [mem_ball,dist_zero_right]; exact hv.trans_le (min_le_left _ _)))
  · obtain ⟨q,hq,rfl⟩ := b₂ (show y ∈ ball (e.cover p) r₂ from hy.trans_le (min_le_right _ _))
    obtain ⟨w,hw⟩ := bring_onto G p q
    obtain ⟨v,rfl⟩ := spread_onto w
    have m : e.normal G p v = e.cover q := by rw [normal,hw]
    refine ⟨v,?_,m⟩
    rw [←dst v (by rwa [hw]),m]; exact hy

/-- The pointwise Lipschitz constant is the length of the gradient. -/
theorem slope_gradient (h : Closed S) (G : Loops S l) {f : Y → ℝ} {p : V}
    (d : DifferentiableAt ℝ ((f ∘ e.map) ∘ S.project) p) :
    Klein.Hexagonal.slope f (e.cover p)^2 = density S (f ∘ e.map) (f ∘ e.map) p := by
  obtain ⟨R⟩ := e.radial h G p
  have z := bring_zero G p
  have d1 : HasFDerivAt ((f ∘ e.map) ∘ S.project) (grad S (f ∘ e.map) p) (Riemann.shift G.chart (bring S p) 0) := by
    rw [z]; exact d.hasFDerivAt
  have d2 := d1.comp (0:V) (Riemann.deriv_shift G.chart (bring S p) 0)
  rw [←spread_zero] at d2
  have d3 := d2.comp (0:ℂ) spread_deriv
  have s := R.slope_eq (f := f) d3
  rw [s,norm_flat]
  rw [spread_zero,G.cometric_move,z]; rfl

#print axioms slope_gradient
#print axioms lipschitz_of_tame

end Uniform
end
end Klein.Fuchs
