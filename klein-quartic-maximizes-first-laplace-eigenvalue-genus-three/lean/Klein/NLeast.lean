import NSweep
import NColour
import NEigen
import FBoundary

/-! # The systole from the first eigenvalue
On a uniformized surface of genus three whose first eigenvalue is at least 2.677930,
the shortest geodesic is longer than 3.92932. The volume comparison used in the trial
function argument is proved here for the distance to the shortest geodesic. -/
namespace Klein.Hexagonal.Tubes
open Set Real MeasureTheory Metric Filter Topology
open scoped NNReal ENNReal
open Klein.Sys
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

/-- The slope does not increase under a map that is locally 1-Lipschitz. -/
theorem slope_local {X Z : Type} [MetricSpace X] [MetricSpace Z] {F : Z → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F) {ρ : X → Z} (cr : Continuous ρ) {x : X}
    (loc : ∀ᶠ y in 𝓝 x, dist (ρ x) (ρ y) ≤ dist x y) : slope (F ∘ ρ) x ≤ slope F (ρ x) := by
  refine le_csInf ⟨_,bound_lipschitz hF (ρ x)⟩ ?_
  rintro s ⟨s0,r,r0,k⟩
  refine csInf_le (bounds_below _ _) ⟨s0,?_⟩
  obtain ⟨δ,d0,hd⟩ := Metric.eventually_nhds_iff.mp (loc.and (cr.continuousAt.eventually (ball_mem_nhds (ρ x) r0)))
  refine ⟨δ,d0,fun y hy => ?_⟩
  obtain ⟨a,b⟩ := hd (show dist y x < δ by rw [dist_comm]; exact hy)
  exact (k (ρ y) (by rw [dist_comm]; exact b)).trans (mul_le_mul_of_nonneg_left a s0)

/-- The trial function comparison for a function that is only locally 1-Lipschitz. -/
theorem local_bound {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [IsFiniteMeasure (μH[2] : Measure X)]
    {ρ : X → ℝ} {C : ℝ≥0} {ℓ : ℝ} (nn : ∀ x, 0 ≤ ρ x) (lip : LipschitzWith C ρ) (loc : ∀ x, ∀ᶠ y in 𝓝 x, dist (ρ x) (ρ y) ≤ dist x y)
    (mp : 0 < (μH[2] : Measure X).real univ)
    (cap : ∀ t : ℝ, 0 ≤ t → area μH[2] ρ t*(4*π) ≤ (μH[2] : Measure X).real univ*ℓ*sinh t)
    (ratio : ∀ s t : ℝ, 0 < s → s ≤ t → area μH[2] ρ t*sinh s ≤ area μH[2] ρ s*sinh t)
    (small : ℓ*sinh R ≤ 4*π) : first X < 2.677930 := by
  let μ := (μH[2] : Measure X)
  let K := μ.real univ/sinh R
  obtain ⟨M,hM⟩ := (isCompact_range lip.continuous).bddAbove
  let Z := Icc (0:ℝ) M
  let τ : X → Z := fun x => ⟨ρ x,nn x,hM ⟨x,rfl⟩⟩
  have lt : LipschitzWith C τ := fun x y => lip x y
  have mt : Measurable τ := lt.continuous.measurable
  let ν := μ.map τ
  haveI : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ τ
  have same (t : ℝ) : area ν (Subtype.val : Z → ℝ) t = area μ ρ t := by
    unfold area
    rw [measureReal_def,Measure.map_apply mt (measurableSet_le measurable_subtype_coe measurable_const)]; rfl
  have whole : ν.real univ = μ.real univ := by
    rw [measureReal_def,Measure.map_apply mt .univ]; rfl
  have h : Profile ν (Subtype.val : Z → ℝ) K := by
    refine ⟨fun z => z.property.1,.subtype_val _,div_pos mp sinh_pos_R,?_,?_,?_⟩
    · rw [whole]; exact (div_mul_cancel₀ _ sinh_pos_R.ne').symm
    · intro t ht
      rw [same]
      have u := cap t ht
      have c := mul_le_mul_of_nonneg_left small mp.le
      have l : μ.real univ*ℓ ≤ K*(4*π) := by
        unfold K
        rw [div_mul_eq_mul_div]
        exact (le_div_iff₀ sinh_pos_R).mpr (by rw [mul_assoc]; exact c)
      apply le_of_mul_le_mul_right _ (by positivity : 0 < 4*π)
      exact u.trans ((mul_le_mul_of_nonneg_right l (sinh_nonneg_iff.mpr ht)).trans_eq (mul_right_comm _ _ _))
    · intro s t hs st
      rw [same,same]; exact ratio s t hs st
  apply Klein.Sys.rayleigh
  intro f g df cg
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
  have cq := h.q_lip.continuous.comp lt.continuous
  have move {k : ℝ → ℝ} (ck : Continuous k) : ∫ x, k (h.q (τ x)) ∂μ = K*R*∫ t in (0:ℝ)..1, k t*cosh (R*t) := by
    rw [←h.integrate ck]
    exact (integral_map mt.aemeasurable (ck.comp h.q_lip.continuous).aestronglyMeasurable).symm
  have u := integralRayleigh (cf.comp cq) (cg.comp cq) mp
    (fun a => by
      obtain ⟨k,hk⟩ := h.test_lip df cg a
      exact ⟨k*C,hk.comp lt⟩)
    (fun a x => by
      obtain ⟨k,hk⟩ := h.test_lip df cg a
      exact (slope_local hk lt.continuous (loc x)).trans (h.chain_bound df cg a (τ x)))
  have m := move (continuous_const (y := (1:ℝ)))
  rw [integral_const,smul_eq_mul,mul_one] at m
  have fm := move (cf.pow 2)
  have gm := move (cg.pow 2)
  simp only [Function.comp_apply,Pi.pow_apply] at u fm gm
  rw [fm,gm,move cf,m] at u
  unfold weighted
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (mul_pos h.pos radius_pos))
  linarith only [u]

#print axioms local_bound
end
end Klein.Hexagonal.Tubes

namespace Klein.Fuchs
open MeasureTheory Set Topology Filter
open scoped Pointwise ENNReal NNReal
open Primitive Primitive.Lifted Darts.Project Pants.Weave.Paving Riemann
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

variable {S : SurfaceGroup} {l : ℕ → ℝ} {G : Geodesics S l}

theorem lor_spots (i : ℕ) (x y s t : ℝ) : lor (spot G i x s).val (spot G i y t).val = √(1+x^2)*√(1+y^2)*Real.cosh (s-t)-x*y := by
  change lor (G.pose i _) (G.pose i _) = _
  rw [(G.posed i).inner,Real.cosh_sub]
  simp only [lor,Lifted.dot]; ring

/-! ### The shortest geodesic is simple -/

include G in
/-- Every deck transformation moves every point at least as far as along its axis. -/
theorem displace (sorted : Monotone l) {γ : S.Δ} (hγ : γ ≠ 1) (v : Sky) : Real.cosh (l 0) ≤ lor v.val (γ • v).val := by
  obtain ⟨i,n,b,hn,rfl⟩ := G.powers γ hγ
  obtain ⟨s,hs⟩ := spot_onto G i (b⁻¹ • v)
  set x := height G i (b⁻¹ • v)
  have e : lor v.val ((b*G.axis i^n*b⁻¹) • v).val = lor (spot G i x s).val (spot G i x (s+n*l i)).val := by
    rw [←spot_shift,hs,mul_smul,mul_smul]
    have := (S.lorentz _ b.property).inner (b⁻¹ • v).val (G.axis i^n • b⁻¹ • v).val
    rw [←this]
    change _ = lor (b • b⁻¹ • v).val _
    rw [smul_inv_smul]; rfl
  rw [e,lor_spots,←pow_two (√_),Real.sq_sqrt (by positivity)]
  have c : Real.cosh (l 0) ≤ Real.cosh (s-(s+n*l i)) := by
    rw [Real.cosh_le_cosh,abs_of_pos (G.positive 0)]
    refine (sorted (Nat.zero_le i)).trans ?_
    rw [sub_add_cancel_left,abs_neg,abs_mul,abs_of_pos (G.positive i)]
    have : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
    nlinarith [G.positive i]
  nlinarith [Real.one_le_cosh (s-(s+n*l i)),sq_nonneg x]

theorem shortest_simple (sorted : Monotone l) : Embedded G [0] := by
  constructor
  · intro i hi
    obtain rfl := List.mem_singleton.mp hi
    have key {r s : ℝ} (hr : 0 ≤ r) (hs : s < l 0) (e : G.path 0 r = G.path 0 s) : s ≤ r := by
      by_contra! rs
      obtain ⟨γ,hγ⟩ := S.cls_eq.mp e
      have k : γ • G.lift 0 r = G.lift 0 s := Subtype.ext hγ
      have ne : γ ≠ 1 := by
        rintro rfl
        rw [one_smul,←spot_zero,←spot_zero] at k
        exact rs.ne (spot_inj G k).2
      have d := displace (G := G) sorted ne (G.lift 0 r)
      rw [k,←spot_zero,←spot_zero,lor_spots] at d
      simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero,Real.sqrt_one,one_mul,mul_zero,sub_zero] at d
      rw [Real.cosh_le_cosh,abs_of_pos (G.positive 0),abs_of_neg (by linarith)] at d
      linarith
    intro r hr s hs e
    exact le_antisymm (key hs.1 hr.2 e.symm) (key hr.1 hs.2 e)
  · intro i hi j hj ij
    exact absurd ((List.mem_singleton.mp hi).trans (List.mem_singleton.mp hj).symm) ij

/-! ### The distance to the curves is locally 1-Lipschitz -/

theorem far_near (i : ℕ) (v w : Sky) {d : ℝ} (d0 : 0 ≤ d) (h : Real.cosh d = lor v.val w.val) : far G i v ≤ far G i w+d := by
  obtain ⟨s,hs⟩ := spot_onto G i v
  obtain ⟨t,ht⟩ := spot_onto G i w
  rw [far,far,←abs_arsinh,←abs_arsinh]
  set x := height G i v
  set y := height G i w
  have c : Real.cosh (Real.arsinh x-Real.arsinh y) ≤ Real.cosh d := by
    rw [h,←hs,←ht,lor_spots,Real.cosh_sub,Real.cosh_arsinh,Real.cosh_arsinh,Real.sinh_arsinh,Real.sinh_arsinh]
    have p : 0 ≤ √(1+x^2)*√(1+y^2) := by positivity
    nlinarith [Real.one_le_cosh (s-t)]
  rw [Real.cosh_le_cosh,abs_of_nonneg d0] at c
  linarith [abs_sub_abs_le_abs_sub (Real.arsinh x) (Real.arsinh y)]

theorem gap_near {c : Primitive.L} (h : S.Discrete) (hc : c ≠ []) (v w : Sky) {d : ℝ} (d0 : 0 ≤ d) (e : Real.cosh d = lor v.val w.val) :
    gap G c (S.cls v) ≤ gap G c (S.cls w)+d := by
  obtain ⟨i,hi,u,hu,g⟩ := gap_attained (G := G) h hc (S.cls w)
  obtain ⟨γ,hγ⟩ := S.cls_eq.mp hu.symm
  have k : γ • w = u := Subtype.ext hγ
  have a : gap G c (S.cls v) ≤ far G i (γ • v) := (le_of_eq (congrArg _ (S.cls_eq.mpr ⟨γ,rfl⟩))).trans (gap_le hi _)
  rw [g,←k]
  exact a.trans (far_near i _ _ d0 (e.trans ((S.lorentz _ γ.property).inner v.val w.val).symm))

theorem total_area (h : GenusThree S) : (h.area G.loops).real univ = 8*Real.pi := by
  rw [measureReal_def,h.toClosed.area_real G.loops,h.total,ENNReal.toReal_ofReal (by positivity)]

namespace Uniform
variable {Y : Type} [MetricSpace Y] (e : Uniform Y S)

include e in
/-- The systole bound. -/
theorem systole (h : GenusThree S) (G : Geodesics S l) (sorted : Monotone l) (high : 2.677930 ≤ Klein.Hexagonal.first Y) : 3.92932 < l 0 := by
  borelize Y
  have hc := h.toClosed
  obtain ⟨c,c0,hm⟩ := e.area_hausdorff hc G.loops
  haveI := e.hausdorff_finite hc G.loops c0 hm
  haveI := h.finite G.loops
  haveI := hc.compactSpace
  haveI : CompactSpace Y := (e.homeo hc).compactSpace
  have E := shortest_simple (G := G) sorted
  have cp : (0:ℝ) < c := lt_of_le_of_ne c.coe_nonneg (Ne.symm (by exact_mod_cast c0))
  let ρ : Y → ℝ := gap G [0] ∘ (e.homeo hc).symm
  have rm (x : S.Point) : ρ (e.map x) = gap G [0] x := congrArg (gap G [0]) ((e.homeo hc).symm_apply_apply x)
  -- locally 1-Lipschitz
  have loc (y : Y) : ∃ U ∈ 𝓝 y, ∀ a ∈ U, ∀ b ∈ U, dist (ρ a) (ρ b) ≤ dist a b := by
    obtain ⟨x,rfl⟩ := e.bijective.2 y
    obtain ⟨p,rfl⟩ := S.project_onto x
    obtain ⟨N,oN,hp,k⟩ := e.isometric p
    refine ⟨e.cover '' N,?_,?_⟩
    · have : e.cover '' N = e.homeo hc '' (S.project '' N) := by rw [image_image]; rfl
      rw [this]
      exact ((e.homeo hc).isOpenMap _ (S.project_open _ oN)).mem_nhds ⟨_,⟨p,hp,rfl⟩,rfl⟩
    · have one (q) (hq : q ∈ N) (r) (hr : r ∈ N) : ρ (e.cover q) ≤ ρ (e.cover r)+dist (e.cover q) (e.cover r) := by
        rw [cover,cover,rm,rm]
        refine gap_near h.discrete (by simp) (S.plane q) (S.plane r) dist_nonneg ?_
        rw [←Half.half_cosh]; exact congrArg _ (k q hq r hr)
      rintro _ ⟨q,hq,rfl⟩ _ ⟨r,hr,rfl⟩
      rw [Real.dist_eq,abs_sub_le_iff]
      have b := one r hr q hq
      rw [dist_comm] at b
      exact ⟨by linarith [one q hq r hr],by linarith⟩
  obtain ⟨C,lip⟩ := lipschitz_of_compact (f := ρ) fun y => by
    obtain ⟨U,hU,k⟩ := loc y
    exact ⟨1,U,hU,LipschitzOnWith.of_dist_le_mul fun a ha b hb => by simpa using k a ha b hb⟩
  have scale (A : Set Y) (hA : MeasurableSet A) : (h.area G.loops).real (e.map ⁻¹' A) = c*(μH[2] : Measure Y).real A := by
    have := congrArg (fun m : Measure Y => (m A).toReal) hm
    simpa [Measure.map_apply e.map_cont.measurable hA,measureReal_def] using this
  have sub (t : ℝ) : (h.area G.loops).real {x | gap G [0] x ≤ t} = c*Klein.Hexagonal.Tubes.area μH[2] ρ t := by
    rw [Klein.Hexagonal.Tubes.area,←scale {y | ρ y ≤ t} (lip.continuous.measurable measurableSet_Iic)]
    congr 1; ext x
    change _ ↔ ρ (e.map x) ≤ t
    rw [rm]; rfl
  have all := scale univ .univ
  rw [preimage_univ,total_area (G := G) h] at all
  have mp : 0 < (μH[2] : Measure Y).real univ := by
    have : 0 < (c:ℝ)*(μH[2] : Measure Y).real univ := all ▸ by positivity
    exact (pos_iff_pos_of_mul_pos this).mp cp
  refine lt_of_not_ge fun low => ?_
  refine absurd high (not_le.mpr (Klein.Hexagonal.Tubes.local_bound (ρ := ρ) (ℓ := l 0) (fun y => gap_nonneg _ _) lip ?_ mp ?_ ?_ ?_))
  · intro y
    obtain ⟨U,hU,k⟩ := loc y
    filter_upwards [hU] with z hz using k y (mem_of_mem_nhds hU) z hz
  · intro t ht
    have a := near_cap hc E ht
    rw [sub] at a
    refine le_of_mul_le_mul_left ?_ cp
    calc (c:ℝ)*(Klein.Hexagonal.Tubes.area μH[2] ρ t*(4*Real.pi)) = c*Klein.Hexagonal.Tubes.area μH[2] ρ t*(4*Real.pi) := by ring
      _ ≤ 2*l 0*Real.sinh t*(4*Real.pi) := mul_le_mul_of_nonneg_right a (by positivity)
      _ = 8*Real.pi*l 0*Real.sinh t := by ring
      _ = _ := by rw [all]; ring
  · intro s t hs st
    have a := near_ratio hc E hs st
    rw [sub,sub,mul_assoc,mul_assoc] at a
    exact le_of_mul_le_mul_left a cp
  · exact (mul_le_mul_of_nonneg_right low Klein.Hexagonal.Tubes.sinh_pos_R.le).trans Klein.Sys.volume.le

#print axioms systole
end Uniform
end
end Klein.Fuchs
