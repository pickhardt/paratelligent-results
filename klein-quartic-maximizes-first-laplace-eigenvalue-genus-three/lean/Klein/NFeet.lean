import NHigh

/-! # The distance to a system of disjoint closed geodesics
The distance is attained, Lipschitz, and has unit gradient almost everywhere off
the curves. Along a normal ray it equals the time until a stopping time, and up to
then no other foot is as near. -/
namespace Klein.Fuchs
open MeasureTheory Set Topology Filter
open scoped Pointwise ENNReal NNReal
open Primitive Primitive.Lifted Darts.Project Pants.Weave.Paving Riemann
open Spline.Axis (time)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

variable {S : SurfaceGroup} {l : ℕ → ℝ} (G : Geodesics S l)

/-- Distance from the `i`-th lifted geodesic. -/
def far (i : ℕ) (v : Sky) : ℝ := Real.arsinh |height G i v|

theorem far_nonneg (i : ℕ) (v : Sky) : 0 ≤ far G i v := Real.arsinh_nonneg_iff.mpr (abs_nonneg _)

theorem abs_arsinh (x : ℝ) : |Real.arsinh x| = Real.arsinh |x| := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h,abs_of_nonneg (Real.arsinh_nonneg_iff.mpr h)]
  · rw [abs_of_nonpos h,abs_of_nonpos (Real.arsinh_nonpos_iff.mpr h),Real.arsinh_neg]

/-- The normal of a translated line. -/
def turned (i : ℕ) (γ : S.Δ) : Space := γ.val.symm (normal G i)

theorem turned_unit (i : ℕ) (γ : S.Δ) : lor (turned G i γ) (turned G i γ) = -1 := by
  rw [turned,(S.lorentz _ γ.property).symm.inner,normal_unit]

theorem rise_turned (i : ℕ) (γ : S.Δ) (v : Sky) : rise (turned G i γ) v.val = height G i (γ • v) := by
  change -lor _ _ = -lor _ (γ.val v.val)
  rw [←(S.lorentz _ γ.property).inner (turned G i γ),turned,γ.val.apply_symm_apply]

theorem far_reach (i : ℕ) (γ : S.Δ) (p : V) : far G i (γ • S.plane p) = |reach S (turned G i γ) p| := by
  rw [far,reach,abs_arsinh,rise_turned]

/-- Points off the curves. -/
def offCut (c : Primitive.L) : Set S.Point := {x | ∀ i ∈ c, ∀ s, G.path i s ≠ x}

/-- Distance to the curves. -/
def gap (c : Primitive.L) (x : S.Point) : ℝ := sInf {d | ∃ i ∈ c, ∃ v : Sky, S.cls v = x ∧ d = far G i v}

variable {G} {c : Primitive.L}

theorem gap_le {i : ℕ} (hi : i ∈ c) (v : Sky) : gap G c (S.cls v) ≤ far G i v :=
  csInf_le ⟨0,by rintro _ ⟨j,_,w,_,rfl⟩; exact far_nonneg G j w⟩ ⟨i,hi,v,rfl,rfl⟩

theorem spot_period (i : ℕ) (v : Sky) : ∃ n : ℤ, ∃ s ∈ Ico 0 (l i), G.axis i^n • v = spot G i (height G i v) s := by
  obtain ⟨s,h⟩ := spot_onto G i v
  refine ⟨-toIcoDiv (G.positive i) 0 s,toIcoMod (G.positive i) 0 s,by simpa using toIcoMod_mem_Ico (G.positive i) 0 s,?_⟩
  conv_lhs => rw [←h]
  rw [spot_shift]; congr 1
  rw [toIcoMod,zsmul_eq_mul]; push_cast; ring

theorem gap_attained (h : S.Discrete) (hc : c ≠ []) (x : S.Point) :
    ∃ i ∈ c, ∃ v : Sky, S.cls v = x ∧ gap G c x = far G i v := by
  obtain ⟨i0,h0⟩ := List.exists_mem_of_ne_nil c hc
  set v0 := S.rep x
  have hv0 : S.cls v0 = x := S.cls_rep x
  set X := |height G i0 v0|
  let B (i : ℕ) : Set Sky := (fun p : V => spot G i p.1 p.2) '' (Icc (-X) X ×ˢ Icc 0 (l i))
  have hB (i : ℕ) : IsCompact (B i) := (isCompact_Icc.prod isCompact_Icc).image (spot_cont G i)
  let T : Set (ℕ × S.Δ) := {q | q.1 ∈ c ∧ q.2 • v0 ∈ B q.1}
  have fT : T.Finite := by
    have f (i : ℕ) : {γ : S.Δ | γ • v0 ∈ B i}.Finite := by
      refine (h {v0} (B i) isCompact_singleton (hB i)).subset fun γ hγ => ?_
      exact Nonempty.ne_empty ⟨γ • v0,⟨v0,rfl,rfl⟩,hγ⟩
    refine (Set.Finite.biUnion (List.finite_toSet c) fun i _ => (f i).image (Prod.mk i)).subset ?_
    rintro ⟨i,γ⟩ ⟨hi,hγ⟩
    exact mem_biUnion hi ⟨γ,hγ,rfl⟩
  have key (i : ℕ) (hi : i ∈ c) (v : Sky) (hv : S.cls v = x) (b : |height G i v| ≤ X) :
      ∃ q ∈ T, far G q.1 (q.2 • v0) = far G i v := by
    obtain ⟨γ,hγ⟩ := S.cls_eq.mp (hv0.trans hv.symm)
    have g : γ • v0 = v := Subtype.ext hγ
    obtain ⟨n,s,hs,e⟩ := spot_period (G := G) i v
    refine ⟨(i,G.axis i^n*γ),⟨hi,?_⟩,?_⟩
    · change (G.axis i^n*γ) • v0 ∈ B i
      rw [mul_smul,g,e]
      exact ⟨(height G i v,s),⟨abs_le.mp b,hs.1,hs.2.le⟩,rfl⟩
    · change far G i ((G.axis i^n*γ) • v0) = _
      rw [mul_smul,g,far,height_shift,far]
  obtain ⟨q0,hq0,_⟩ := key i0 h0 v0 hv0 le_rfl
  obtain ⟨q,hq,m⟩ := Set.exists_min_image T (fun q => far G q.1 (q.2 • v0)) fT ⟨q0,hq0⟩
  have cq : S.cls (q.2 • v0) = x := (S.cls_eq.mpr ⟨q.2,rfl⟩).symm.trans hv0
  refine ⟨q.1,hq.1,q.2 • v0,cq,le_antisymm ?_ ?_⟩
  · rw [←cq]; exact gap_le hq.1 _
  · refine le_csInf ⟨_,i0,h0,v0,hv0,rfl⟩ ?_
    rintro _ ⟨i,hi,v,hv,rfl⟩
    rcases le_or_lt |height G i v| X with b|b
    · obtain ⟨r,hr,e⟩ := key i hi v hv b
      rw [←e]; exact m r hr
    · obtain ⟨r,hr,e⟩ := key i0 h0 v0 hv0 le_rfl
      exact ((m r hr).trans_eq e).trans (Real.arsinh_le_arsinh.mpr b.le)

theorem gap_nonneg (c : Primitive.L) (x : S.Point) : 0 ≤ gap G c x := by
  refine Real.sInf_nonneg ?_
  rintro _ ⟨i,_,v,_,rfl⟩; exact far_nonneg G i v

theorem gap_zero {i : ℕ} (hi : i ∈ c) (s : ℝ) : gap G c (G.path i s) = 0 := by
  refine le_antisymm ((gap_le hi (G.lift i s)).trans_eq ?_) (gap_nonneg _ _)
  rw [far,←spot_zero,height_spot]; simp

theorem gap_pos (h : S.Discrete) (hc : c ≠ []) {x : S.Point} : 0 < gap G c x ↔ x ∈ offCut G c := by
  constructor
  · rintro p i hi s rfl
    exact p.ne' (gap_zero hi s)
  · intro o
    refine lt_of_le_of_ne (gap_nonneg _ _) fun e => ?_
    obtain ⟨i,hi,v,rfl,g⟩ := gap_attained h hc x
    rw [←e,far] at g
    have z : height G i v = 0 := abs_eq_zero.mp (Real.arsinh_eq_zero_iff.mp g.symm)
    obtain ⟨s,k⟩ := spot_onto G i v
    rw [z,spot_zero] at k
    exact o i hi s (congrArg S.cls k)

theorem gap_lipschitz (h : S.Discrete) (hc : c ≠ []) : LipschitzWith 2 (gap G c ∘ S.project) := by
  refine LipschitzWith.of_le_add_mul 2 fun p q => ?_
  obtain ⟨i,hi,v,hv,g⟩ := gap_attained (G := G) h hc (S.project q)
  obtain ⟨γ,hγ⟩ := S.cls_eq.mp hv.symm
  have e : γ • S.plane q = v := Subtype.ext hγ
  have a : gap G c (S.project p) ≤ far G i (γ • S.plane p) := by
    refine le_trans (le_of_eq ?_) (gap_le hi _)
    exact congrArg _ (S.cls_eq.mpr ⟨γ,rfl⟩)
  have b := (reach_lipschitz S (turned_unit G i γ)).dist_le_mul p q
  change gap G c (S.project p) ≤ gap G c (S.project q)+_
  rw [g,←e]
  rw [far_reach] at a ⊢
  have t := abs_sub_abs_le_abs_sub (reach S (turned G i γ) p) (reach S (turned G i γ) q)
  rw [Real.dist_eq] at b
  linarith

theorem gap_cont (h : S.Discrete) (hc : c ≠ []) : Continuous (gap G c) := by
  have q : IsQuotientMap S.project := S.project_open.isQuotientMap S.project_cont S.project_onto
  exact q.continuous_iff.mpr (gap_lipschitz h hc).continuous

theorem offCut_open (h : S.Discrete) (hc : c ≠ []) : IsOpen (offCut G c) := by
  have : offCut G c = {x | 0 < gap G c x} := by ext x; exact (gap_pos h hc).symm
  rw [this]; exact isOpen_lt continuous_const (gap_cont h hc)

/-! ### Feet -/

theorem path_shift (i : ℕ) (n : ℤ) (s : ℝ) : G.path i (s+n*l i) = G.path i s := by
  change S.cls _ = S.cls _
  rw [←spot_zero,←spot_zero,←spot_shift]
  exact (S.cls_eq.mpr ⟨G.axis i^n,rfl⟩).symm

theorem path_equal {i : ℕ} (inj : InjOn (G.path i) (Ico 0 (l i))) {s t : ℝ} (e : G.path i s = G.path i t) :
    ∃ n : ℤ, t = s+n*l i := by
  have k (r : ℝ) : ∃ n : ℤ, r+n*l i ∈ Ico 0 (l i) := by
    refine ⟨-toIcoDiv (G.positive i) 0 r,?_⟩
    have := toIcoMod_mem_Ico (G.positive i) 0 r
    rw [toIcoMod,zsmul_eq_mul,zero_add] at this
    push_cast; rwa [neg_mul,←sub_eq_add_neg]
  obtain ⟨n,hn⟩ := k s
  obtain ⟨m,hm⟩ := k t
  have := inj hn hm (by rw [path_shift,path_shift,e])
  exact ⟨n-m,by push_cast; linarith⟩

/-- Embedded disjoint curves. -/
def Embedded (G : Geodesics S l) (c : Primitive.L) : Prop := (∀ i ∈ c, InjOn (G.path i) (Ico 0 (l i))) ∧
  ∀ i ∈ c, ∀ j ∈ c, i ≠ j → ∀ r s, G.path i r ≠ G.path j s

/-- A translate that lies on a curve of the system is the obvious one. -/
theorem foot_same (E : Embedded G c) {i j : ℕ} (hi : i ∈ c) (hj : j ∈ c) (γ : S.Δ) (s : ℝ)
    (z : height G j (γ • G.lift i s) = 0) : i = j ∧ ∃ n : ℤ, γ = G.axis i^n := by
  obtain ⟨t,ht⟩ := spot_onto G j (γ • G.lift i s)
  rw [z,spot_zero] at ht
  have e : G.path i s = G.path j t := (S.cls_eq.mpr ⟨γ,rfl⟩).trans (congrArg S.cls ht).symm
  have ij : i = j := by
    by_contra n; exact E.2 i hi j hj n s t e
  subst ij
  obtain ⟨n,rfl⟩ := path_equal (E.1 i hi) e
  refine ⟨rfl,n,?_⟩
  rw [←spot_zero,←spot_shift,spot_zero] at ht
  have k : ((G.axis i^n)⁻¹*γ) • G.lift i s = G.lift i s := by rw [mul_smul,←ht,inv_smul_smul]
  exact (inv_mul_eq_one.mp (G.free _ (G.lift i s).property (congrArg Subtype.val k))).symm

/-- Before the last time at which its foot is nearest, a normal ray has no other nearest foot. -/
theorem star (E : Embedded G c) {i : ℕ} (hi : i ∈ c) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x y s : ℝ} (hx : 0 < x) (hy : x < y)
    (near : gap G c (S.cls (spot G i (σ*y) s)) = Real.arsinh y) {j : ℕ} (hj : j ∈ c) (γ : S.Δ)
    (le : far G j (γ • spot G i (σ*x) s) ≤ Real.arsinh x) : i = j ∧ ∃ n : ℤ, γ = G.axis i^n := by
  apply foot_same E hi hj γ s
  by_contra ne
  obtain ⟨b,hb,f⟩ := rise_spot G i (turned_unit G j γ) s
  simp only [rise_turned] at hb f
  have s2 : σ^2 = 1 := by rcases hσ with h|h <;> simp [h]
  have k (z : ℝ) : height G j (γ • spot G i (σ*z) s) = height G j (γ • G.lift i s)*√(1+z^2)+(b*σ)*z := by
    rw [f,mul_pow,s2,one_mul]; ring
  have a : y ≤ |height G j (γ • G.lift i s)*√(1+y^2)+(b*σ)*y| := by
    rw [←k]
    apply Real.arsinh_le_arsinh.mp
    rw [←near]
    refine le_trans (le_of_eq ?_) (gap_le hj _)
    exact congrArg _ (S.cls_eq.mpr ⟨γ,rfl⟩)
  have q := ray_star ne (by rw [mul_pow,s2,mul_one]; exact hb) hx hy a
  rw [←k] at q
  exact absurd (Real.arsinh_le_arsinh.mp le) (not_le.mpr q)

theorem far_spot (i : ℕ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x : ℝ} (hx : 0 ≤ x) (s : ℝ) : far G i (spot G i (σ*x) s) = Real.arsinh x := by
  rw [far,height_spot,abs_mul]
  have : |σ| = 1 := by rcases hσ with h|h <;> simp [h]
  rw [this,one_mul,abs_of_nonneg hx]

theorem star_gap (h : S.Discrete) (E : Embedded G c) {i : ℕ} (hi : i ∈ c) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x y s : ℝ} (hx : 0 ≤ x) (hy : x ≤ y)
    (near : gap G c (S.cls (spot G i (σ*y) s)) = Real.arsinh y) :
    gap G c (S.cls (spot G i (σ*x) s)) = Real.arsinh x := by
  rcases hy.eq_or_lt with rfl|hy
  · exact near
  rcases hx.eq_or_lt with rfl|hx
  · rw [mul_zero,spot_zero,Real.arsinh_zero]; exact gap_zero hi s
  refine le_antisymm ((gap_le hi _).trans_eq (far_spot i hσ hx.le s)) ?_
  obtain ⟨j,hj,v,hv,g⟩ := gap_attained (G := G) h (List.ne_nil_of_mem hi) (S.cls (spot G i (σ*x) s))
  obtain ⟨γ,hγ⟩ := S.cls_eq.mp hv.symm
  have e : γ • spot G i (σ*x) s = v := Subtype.ext hγ
  by_contra! lt
  rw [g,←e] at lt
  obtain ⟨rfl,n,rfl⟩ := star E hi hσ hx hy near hj γ lt.le
  rw [far,height_shift] at lt
  exact absurd (far_spot (G := G) i hσ hx.le s) lt.ne

/-! ### Two colours -/

/-- The surface off the curves is coloured by two colours, locally constantly,
with different colours on the two sides of each curve. -/
structure Colour (G : Geodesics S l) (c : Primitive.L) (side : S.Point → Bool) : Prop where
  split : ∀ e, MeasurableSet {x | side x = e}
  stay : ∀ x ∈ offCut G c, ∀ᶠ y in 𝓝 x, side y = side x
  bank : ∀ e, ∀ i ∈ c, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ s, ∀ᶠ x in 𝓝[>] (0:ℝ),
    side (S.cls (spot G i (σ*x) s)) = e ∧ side (S.cls (spot G i (-σ*x) s)) = !e

variable {side : S.Point → Bool}

theorem Colour.connected (C : Colour G c side) {A : Set S.Point} (hA : IsPreconnected A) (o : A ⊆ offCut G c)
    {x y : S.Point} (hx : x ∈ A) (hy : y ∈ A) : side x = side y := by
  refine hA.constant_of_mapsTo (S := A) (T := univ) (f := side) ?_ (mapsTo_univ _ _) hx hy
  intro z hz
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt,nhds_discrete Bool,tendsto_pure]
  exact C.stay z (o hz)

/-- Both colours together form Lipschitz functions of the distance. -/
theorem Colour.tame (C : Colour G c side) (h : S.Discrete) (hc : c ≠ []) (e : Bool) : Tame S (mask (gap G c) side e) := by
  have L := gap_lipschitz (G := G) h hc
  have w : LipschitzWith 2 (mask (gap G c) side e ∘ S.project) := by
    refine LipschitzWith.of_le_add_mul 2 fun p q => ?_
    have mz (x : S.Point) : 0 ≤ mask (gap G c) side e x := by
      unfold mask; split
      · exact le_min (gap_nonneg _ _) (by norm_num)
      · exact le_rfl
    change mask _ _ _ (S.project p) ≤ mask _ _ _ (S.project q)+_
    have np : 0 ≤ (2:ℝ≥0)*dist p q := by positivity
    by_cases hp : side (S.project p) = e
    · have dl := (L.dist_le_mul p q)
      rw [Real.dist_eq] at dl
      have dl' := (abs_le.mp dl).2
      change gap G c (S.project p)-gap G c (S.project q) ≤ _ at dl'
      by_cases hq : side (S.project q) = e
      · simp only [mask,if_pos hp,if_pos hq]
        rw [←min_add_add_right]
        exact min_le_min (by linarith) (by linarith)
      · -- the segment meets a curve
        have : ∃ z ∈ segment ℝ p q, S.project z ∉ offCut G c := by
          by_contra! o
          apply hq
          rw [←hp]
          refine (C.connected (A := S.project '' segment ℝ p q) ((convex_segment p q).isPreconnected.image _ S.project_cont.continuousOn) ?_
            ⟨p,left_mem_segment _ _ _,rfl⟩ ⟨q,right_mem_segment _ _ _,rfl⟩).symm
          rintro _ ⟨z,hz,rfl⟩; exact o z hz
        obtain ⟨z,hz,nz⟩ := this
        have g0 : gap G c (S.project z) = 0 := le_antisymm (not_lt.mp fun k => nz ((gap_pos h hc).mp k)) (gap_nonneg _ _)
        have a := L.dist_le_mul p z
        rw [Real.dist_eq] at a
        change |gap G c (S.project p)-gap G c (S.project z)| ≤ _ at a
        rw [g0,sub_zero,abs_of_nonneg (gap_nonneg _ _)] at a
        have dz : dist p z ≤ dist p q := by
          have := (convex_closedBall p (dist p q)).segment_subset (Metric.mem_closedBall_self dist_nonneg)
            (Metric.mem_closedBall.mpr (dist_comm q p).le) hz
          rw [dist_comm]; exact this
        simp only [mask,if_pos hp,if_neg hq,zero_add]
        exact (min_le_left _ _).trans (a.trans (by gcongr))
    · have : mask (gap G c) side e (S.project p) = 0 := by simp only [mask,if_neg hp]
      rw [this]; linarith [mz (S.project q)]
  exact w.locallyLipschitz

/-- The distance has unit gradient. -/
theorem Colour.unit (C : Colour G c side) (h : Closed S) (hc : c ≠ []) (e : Bool) :
    ∀ᵐ x ∂h.area G.loops, side x = e → 0 < gap G c x → gap G c x < 0.9 →
      energyDensity S (mask (gap G c) side e) x = 1 := by
  apply almost_surface G.loops h
  have T := C.tame h.discrete hc e
  filter_upwards [gradient_ae T] with p hp hs h0 h1
  rw [density_project G.loops,density]
  obtain ⟨i,hi,v,hv,g⟩ := gap_attained (G := G) h.discrete hc (S.project p)
  obtain ⟨γ,hγ⟩ := S.cls_eq.mp hv.symm
  have ev : γ • S.plane p = v := Subtype.ext hγ
  rw [←ev,far_reach] at g
  obtain ⟨L,hL,cL⟩ := reach_deriv S (turned_unit G i γ) p
  set f := reach S (turned G i γ)
  have f0 : f p ≠ 0 := by intro z; rw [g,z,abs_zero] at h0; exact lt_irrefl _ h0
  obtain ⟨σ,hσ,hf⟩ : ∃ σ : ℝ, σ^2 = 1 ∧ HasFDerivAt (fun q => |f q|) (σ • L) p := by
    rcases lt_or_gt_of_ne f0 with n|n
    · exact ⟨-1,by norm_num,by
        rw [show (-1:ℝ) • L = -L from ContinuousLinearMap.ext fun w => by change (-1:ℝ)*L w = -(L w); ring]
        refine hL.neg.congr_of_eventuallyEq ?_
        filter_upwards [hL.continuousAt.eventually_lt continuousAt_const n] with q hq
        exact abs_of_neg hq⟩
    · exact ⟨1,by norm_num,by
        rw [show (1:ℝ) • L = L from ContinuousLinearMap.ext fun w => by change (1:ℝ)*L w = L w; ring]
        refine hL.congr_of_eventuallyEq ?_
        filter_upwards [continuousAt_const.eventually_lt hL.continuousAt n] with q hq
        exact abs_of_pos hq⟩
  have near : ∀ᶠ q in 𝓝 p, mask (gap G c) side e (S.project q) = gap G c (S.project q) := by
    have a := S.project_cont.continuousAt.eventually (C.stay _ ((gap_pos h.discrete hc).mp h0))
    have b := (gap_lipschitz (G := G) h.discrete hc).continuous.continuousAt.eventually_lt (continuousAt_const (y := (0.9:ℝ))) h1
    filter_upwards [a,b] with q hq bq
    simp only [mask,if_pos (hq.trans hs)]
    exact min_eq_left (le_of_lt bq)
  have m : IsLocalMin (fun q => |f q|-(mask (gap G c) side e ∘ S.project) q) p := by
    filter_upwards [near] with q hq
    change |f p|-mask _ _ _ (S.project p) ≤ |f q|-mask _ _ _ (S.project q)
    rw [near.self_of_nhds,hq,g,sub_self,sub_nonneg,←far_reach]
    refine le_trans (le_of_eq ?_) (gap_le hi _)
    exact congrArg _ (S.cls_eq.mpr ⟨γ,rfl⟩)
  have z := m.hasFDerivAt_eq_zero (hf.sub hp.hasFDerivAt)
  have eq : grad S (mask (gap G c) side e) p = σ • L := (sub_eq_zero.mp z).symm
  rw [eq,cometric_smul,cometric_symm,cometric_smul,cL]
  linarith

#print axioms star_gap
#print axioms Colour.tame
#print axioms Colour.unit
end
end Klein.Fuchs
