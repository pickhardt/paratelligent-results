import NNormal

/-! # The area near one simple closed geodesic
The normal rays of a simple closed geodesic sweep out the surface up to their stopping
times. The area within distance `t` is therefore at most `2 L sinh t`, and its quotient
by `sinh t` does not increase. This is the two-dimensional case of the relative volume
comparison for the distance to a hypersurface. -/
namespace Klein.Fuchs
open MeasureTheory Set Topology Filter
open scoped Pointwise ENNReal NNReal
open Primitive Primitive.Lifted Darts.Project Pants.Weave.Paving Riemann
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

variable {S : SurfaceGroup} {l : ℕ → ℝ} (G : Geodesics S l) (i : ℕ)

/-- The two sides. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1
theorem sgn_ok (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by cases b <;> simp [sgn]

/-- The surface point at distance `p.1` on the ray from `p.2`. -/
def shoot (b : Bool) (p : V) : S.Point := S.project (push G i (sgn b) p)

theorem shoot_eq (b : Bool) (p : V) : shoot G i b p = S.cls (spot G i (sgn b*Real.sinh p.1) p.2) := push_project G i _ p
theorem shoot_cont (b : Bool) : Continuous (shoot G i b) := S.project_cont.comp (push_cont G i _)

/-- The rays before their stopping times. -/
def lit (b : Bool) : Set V := {p | 0 < p.1 ∧ p.2 ∈ Ico 0 (l i) ∧ ∃ q : ℚ, p.1 < q ∧ gap G [i] (shoot G i b (q,p.2)) = q}

variable {G i}

theorem ray_down (h : S.Discrete) (E : Embedded G [i]) (b : Bool) {r u s : ℝ} (r0 : 0 ≤ r) (ru : r ≤ u) (g : gap G [i] (shoot G i b (u,s)) = u) :
    gap G [i] (shoot G i b (r,s)) = r := by
  rw [shoot_eq] at g ⊢
  have := star_gap h E (List.mem_singleton_self i) (sgn_ok b) (Real.sinh_nonneg_iff.mpr r0) (Real.sinh_le_sinh.mpr ru) (by rw [Real.arsinh_sinh]; exact g)
  rwa [Real.arsinh_sinh] at this

theorem lit_measurable (h : S.Discrete) (b : Bool) : MeasurableSet (lit G i b) := by
  have : lit G i b = {p : V | 0 < p.1} ∩ ({p : V | p.2 ∈ Ico 0 (l i)} ∩ ⋃ q : ℚ, {p : V | p.1 < q ∧ gap G [i] (shoot G i b (q,p.2)) = q}) := by
    ext p; simp [lit]
  rw [this]
  refine (measurableSet_lt measurable_const measurable_fst).inter ((measurable_snd measurableSet_Ico).inter (.iUnion fun q => ?_))
  refine (measurableSet_lt measurable_fst measurable_const).inter ?_
  have co : Continuous fun p : V => gap G [i] (shoot G i b (q,p.2)) :=
    (gap_cont h (by simp)).comp ((shoot_cont G i b).comp (continuous_const.prodMk continuous_snd))
  exact co.measurable (measurableSet_singleton _)

theorem lit_down (b : Bool) {r u s : ℝ} (r0 : 0 < r) (ru : r ≤ u) (m : (u,s) ∈ lit G i b) : (r,s) ∈ lit G i b := by
  obtain ⟨_,hs,q,uq,g⟩ := m
  exact ⟨r0,hs,q,lt_of_le_of_lt ru uq,g⟩

theorem lit_gap (h : S.Discrete) (E : Embedded G [i]) {b : Bool} {p : V} (m : p ∈ lit G i b) : gap G [i] (shoot G i b p) = p.1 := by
  obtain ⟨p0,_,q,pq,g⟩ := m
  exact ray_down h E b p0.le pq.le g

/-- Different visible rays do not meet. -/
theorem lit_unique (h : S.Discrete) (E : Embedded G [i]) {b d : Bool} {p q : V} (hp : p ∈ lit G i b) (hq : q ∈ lit G i d)
    (e : shoot G i b p = shoot G i d q) : b = d ∧ p = q := by
  have hi : i ∈ [i] := List.mem_singleton_self i
  have tr : p.1 = q.1 := by rw [←lit_gap h E hp,←lit_gap h E hq,e]
  obtain ⟨t,s⟩ := p
  obtain ⟨r,z⟩ := q
  simp only at tr
  subst tr
  obtain ⟨t0,hs,u,tu,g⟩ := hp
  obtain ⟨_,hz,_⟩ := hq
  simp only at t0 hs tu g hz
  rw [shoot_eq] at g
  rw [shoot_eq,shoot_eq] at e
  obtain ⟨γ,hγ⟩ := S.cls_eq.mp e
  have k : γ • spot G i (sgn b*Real.sinh t) s = spot G i (sgn d*Real.sinh t) z := Subtype.ext hγ
  have sh := Real.sinh_pos_iff.mpr t0
  obtain ⟨_,n,rfl⟩ := star E hi (sgn_ok b) sh (Real.sinh_lt_sinh.mpr tu) (by rw [Real.arsinh_sinh]; exact g) hi γ
    (by rw [k]; exact (far_spot i (sgn_ok d) sh.le z).le)
  rw [spot_shift] at k
  obtain ⟨f1,f2⟩ := spot_inj G k
  have bd : sgn b = sgn d := mul_right_cancel₀ sh.ne' f1
  have lp := G.positive i
  have n0 : n = 0 := by
    have a : (n:ℝ)*l i < 1*l i := by linarith [hz.2,hs.1]
    have b : (-1:ℝ)*l i < n*l i := by linarith [hz.1,hs.2]
    have a' : (n:ℝ) < 1 := lt_of_mul_lt_mul_right a lp.le
    have b' : (-1:ℝ) < n := lt_of_mul_lt_mul_right b lp.le
    have a'' : n < 1 := by exact_mod_cast a'
    have b'' : -1 < n := by exact_mod_cast b'
    omega
  refine ⟨?_,Prod.ext rfl ?_⟩
  · cases b <;> cases d <;> simp [sgn] at bd ⊢ <;> norm_num at bd
  · change s = z
    rw [←f2,n0]; simp

/-- The endpoints of the rays. -/
def tips (G : Geodesics S l) (i : ℕ) (b : Bool) : Set V :=
  {p | p.1 = 0} ∪ {p | gap G [i] (shoot G i b p) = p.1 ∧ 0 < p.1 ∧ ¬ ∃ q : ℚ, p.1 < q ∧ gap G [i] (shoot G i b (q,p.2)) = q}

theorem tips_measurable (h : S.Discrete) (b : Bool) : MeasurableSet (tips G i b) := by
  refine (measurableSet_eq_fun measurable_fst measurable_const).union ?_
  have a : MeasurableSet {p : V | gap G [i] (shoot G i b p) = p.1} :=
    measurableSet_eq_fun ((gap_cont h (by simp)).comp (shoot_cont G i b)).measurable measurable_fst
  have c : MeasurableSet {p : V | ∃ q : ℚ, p.1 < q ∧ gap G [i] (shoot G i b (q,p.2)) = q} := by
    rw [setOf_exists]
    refine .iUnion fun q => (measurableSet_lt measurable_fst measurable_const).inter ?_
    have co : Continuous fun p : V => gap G [i] (shoot G i b (q,p.2)) :=
      (gap_cont h (by simp)).comp ((shoot_cont G i b).comp (continuous_const.prodMk continuous_snd))
    exact co.measurable (measurableSet_singleton _)
  exact a.inter ((measurableSet_lt measurable_const measurable_fst).inter c.compl)

theorem tips_null (h : S.Discrete) (E : Embedded G [i]) (b : Bool) : (volume : Measure V) (tips G i b) = 0 := by
  rw [Measure.volume_eq_prod,Measure.prod_apply_symm (tips_measurable h b)]
  refine (lintegral_congr fun s => ?_).trans lintegral_zero
  have sub : {r : ℝ | gap G [i] (shoot G i b (r,s)) = r ∧ 0 < r ∧ ¬ ∃ q : ℚ, r < q ∧ gap G [i] (shoot G i b (q,s)) = q}.Subsingleton := by
    have key {r t : ℝ} (r0 : 0 < r) (nr : ¬ ∃ q : ℚ, r < q ∧ gap G [i] (shoot G i b (q,s)) = q) (gt : gap G [i] (shoot G i b (t,s)) = t) : t ≤ r := by
      by_contra! rt
      obtain ⟨q,q1,q2⟩ := exists_rat_btwn rt
      exact nr ⟨q,q1,ray_down h E b (r0.trans q1).le q2.le gt⟩
    rintro r ⟨gr,r0,nr⟩ t ⟨gt,t0,nt⟩
    exact le_antisymm (key t0 nt gr) (key r0 nr gt)
  exact measure_union_null (Real.volume_singleton (a := 0)) (sub.measure_zero _)

/-- Almost every point lies on exactly one visible ray, at its distance to the geodesic. -/
theorem lit_cover (h : Closed S) (E : Embedded G [i]) :
    ∀ᵐ x ∂h.area G.loops, ∃ b, ∃ p ∈ lit G i b, shoot G i b p = x := by
  apply almost_surface G.loops h
  haveI := h.discrete.plane
  haveI := group_countable S.Δ V
  haveI := G.area_invariant
  have bad : (volume : Measure V) (⋃ b : Bool, ⋃ γ : S.Δ, (γ • ·) ⁻¹' (push G i (sgn b) '' tips G i b)) = 0 := by
    refine measure_iUnion_null fun b => measure_iUnion_null fun γ => plane_null ?_
    have z : SurfaceGroup.skyArea (push G i (sgn b) '' tips G i b) = 0 := by
      have mp := push_area G i (sgn_ok b)
      have mI : MeasurableSet (push G i (sgn b) '' tips G i b) :=
        (tips_measurable h.discrete b).image_of_continuousOn_injOn (push_cont G i _).continuousOn (push_inj G i (sgn_ok b)).injOn
      rw [←mp.measure_preimage mI.nullMeasurableSet,preimage_image_eq _ (push_inj G i (sgn_ok b))]
      exact withDensity_absolutelyContinuous _ _ (tips_null h.discrete E b)
    have mp : MeasurePreserving (fun v : V => γ • v) SurfaceGroup.skyArea SurfaceGroup.skyArea :=
      ⟨(continuous_const_smul γ).measurable,Measure.ext fun T hT => by
        rw [Measure.map_apply (continuous_const_smul _).measurable hT]
        exact measure_preimage_smul_of_nullMeasurableSet hT.nullMeasurableSet _⟩
    exact mp.quasiMeasurePreserving.preimage_null z
  filter_upwards [measure_zero_iff_ae_nmem.mp bad] with v hv
  obtain ⟨j,hj,w,hw,g⟩ := gap_attained (G := G) h.discrete (c := [i]) (by simp) (S.project v)
  obtain rfl := List.mem_singleton.mp hj
  obtain ⟨γ,hγ⟩ := S.cls_eq.mp hw.symm
  have ew : γ • S.plane v = w := Subtype.ext hγ
  obtain ⟨n,s,hs',en⟩ := spot_period (G := G) j w
  set x := height G j w
  set t := gap G [j] (S.project v)
  have t0 : 0 ≤ t := gap_nonneg _ _
  have xt : |x| = Real.sinh t := by rw [g,far,Real.sinh_arsinh]
  have plane : (G.axis j^n*γ) • v = slide G j (x,s) := by
    apply S.plane.injective
    rw [S.plane_smul,mul_smul,ew,en,slide,S.plane.apply_symm_apply]
  have two : ∃ b, x = sgn b*Real.sinh t := by
    rcases abs_choice x with a|a
    · exact ⟨false,by simp [sgn]; linarith⟩
    · exact ⟨true,by simp [sgn]; linarith⟩
  obtain ⟨b,hb⟩ := two
  have eq : slide G j (x,s) = push G j (sgn b) (t,s) := by rw [push,hb]
  have pj : shoot G j b (t,s) = S.project v := by
    rw [shoot,←eq,←plane]; exact ((S.project_eq _ _).mpr ⟨_,rfl⟩).symm
  have no : (t,s) ∉ tips G j b := fun k =>
    hv (mem_iUnion_of_mem b (mem_iUnion_of_mem (G.axis j^n*γ) ⟨_,k,by rw [←eq]; exact plane.symm⟩))
  have tp : 0 < t := lt_of_le_of_ne t0 fun z => no (.inl z.symm)
  refine ⟨b,(t,s),⟨tp,hs',?_⟩,pj⟩
  by_contra k
  exact no (.inr ⟨by rw [pj],tp,k⟩)

/-! ### Area -/

/-- The weighted length of the visible part of one ray up to time `t`. -/
def beam (G : Geodesics S l) (i : ℕ) (b : Bool) (t s : ℝ) : ℝ≥0∞ := ∫⁻ r in {r | (r,s) ∈ lit G i b ∧ r ≤ t}, swell r

theorem swell_integral {t : ℝ} (ht : 0 ≤ t) : ∫⁻ r in Ioc 0 t, swell r = ENNReal.ofReal (Real.sinh t) := by
  have hi := Real.continuous_cosh.intervalIntegrable (μ := volume) 0 t
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_sinh x) hi
  rw [Real.sinh_zero,sub_zero,intervalIntegral.integral_of_le ht] at this
  rw [←this]
  exact (ofReal_integral_eq_lintegral_ofReal hi.1 (.of_forall fun x => (Real.cosh_pos x).le)).symm

theorem beam_le (b : Bool) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) : beam G i b t s ≤ (Ico 0 (l i)).indicator (fun _ => ENNReal.ofReal (Real.sinh t)) s := by
  by_cases hs : s ∈ Ico 0 (l i)
  · rw [indicator_of_mem hs,←swell_integral ht]
    exact lintegral_mono_set fun r hr => ⟨hr.1.1,hr.2⟩
  · have : {r | (r,s) ∈ lit G i b ∧ r ≤ t} = ∅ := eq_empty_of_forall_not_mem fun r hr => hs hr.1.2.1
    rw [beam,this]; simp

theorem beam_ratio (b : Bool) {u t : ℝ} (hu : 0 < u) (ut : u ≤ t) (s : ℝ) :
    beam G i b t s*ENNReal.ofReal (Real.sinh u) ≤ beam G i b u s*ENNReal.ofReal (Real.sinh t) := by
  by_cases m : (u,s) ∈ lit G i b
  · have e : beam G i b u s = ENNReal.ofReal (Real.sinh u) := by
      rw [←swell_integral hu.le,beam]
      congr 2
      ext r
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨lit_down b h.1 h.2 m,h.2⟩⟩
    have k : beam G i b t s ≤ ENNReal.ofReal (Real.sinh t) := by
      have := beam_le (G := G) (i := i) b (hu.le.trans ut) s
      rwa [indicator_of_mem m.2.1] at this
    rw [e,mul_comm (ENNReal.ofReal (Real.sinh u))]
    exact mul_le_mul_right' k _
  · refine mul_le_mul' (lintegral_mono_set ?_) (ENNReal.ofReal_le_ofReal (Real.sinh_le_sinh.mpr ut))
    rintro r ⟨h,_⟩
    refine ⟨h,not_lt.mp fun n => ?_⟩
    exact m (lit_down b hu (le_of_lt n) h)

theorem lit_area (h : Closed S) (E : Embedded G [i]) (b : Bool) (t : ℝ) :
    MeasurableSet (shoot G i b '' (lit G i b ∩ {p | p.1 ≤ t})) ∧
      h.area G.loops (shoot G i b '' (lit G i b ∩ {p | p.1 ≤ t})) = ∫⁻ s, beam G i b t s := by
  set Q := lit G i b ∩ {p : V | p.1 ≤ t}
  have mQ : MeasurableSet Q := (lit_measurable h.discrete b).inter (measurableSet_le measurable_fst measurable_const)
  have mK : MeasurableSet (push G i (sgn b) '' Q) := mQ.image_of_continuousOn_injOn (push_cont G i _).continuousOn (push_inj G i (sgn_ok b)).injOn
  have inj : InjOn S.project (push G i (sgn b) '' Q) := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ k
    rw [(lit_unique h.discrete E hp.1 hq.1 k).2]
  obtain ⟨mI,k⟩ := area_piece G h mK inj
  have im : shoot G i b '' Q = S.project '' (push G i (sgn b) '' Q) := by rw [image_image]; rfl
  rw [im]
  refine ⟨mI,?_⟩
  have := congrArg (fun m : Measure S.Point => m univ) k
  simp only [Measure.restrict_apply_univ] at this
  rw [this,Measure.map_apply S.project_cont.measurable .univ,preimage_univ,Measure.restrict_apply_univ]
  have mp := push_area G i (sgn_ok b)
  rw [←mp.measure_preimage mK.nullMeasurableSet,preimage_image_eq _ (push_inj G i (sgn_ok b)),withDensity_apply _ mQ,
    ←lintegral_indicator mQ,Measure.volume_eq_prod,
    lintegral_prod_symm (Q.indicator fun p : ℝ × ℝ => swell p.1) ((swell_measurable.comp measurable_fst).indicator mQ).aemeasurable]
  refine lintegral_congr fun s => ?_
  have ms : MeasurableSet {r : ℝ | (r,s) ∈ lit G i b ∧ r ≤ t} := (measurable_id.prodMk measurable_const) mQ
  rw [beam,←lintegral_indicator ms]
  rfl

/-- The area within distance `t` of the geodesic. -/
theorem near_area (h : Closed S) (E : Embedded G [i]) (t : ℝ) :
    h.area G.loops {x | gap G [i] x ≤ t} = (∫⁻ s, beam G i false t s)+∫⁻ s, beam G i true t s := by
  obtain ⟨m0,a0⟩ := lit_area h E false t
  obtain ⟨m1,a1⟩ := lit_area h E true t
  rw [←a0,←a1,←measure_union ?_ m1]
  · refine measure_congr ?_
    filter_upwards [lit_cover h E] with x hx
    refine propext ⟨fun k => ?_,?_⟩
    · obtain ⟨b,p,hp,rfl⟩ := hx
      have k' : p.1 ≤ t := by rw [←lit_gap h.discrete E hp]; exact k
      cases b
      · exact .inl ⟨p,⟨hp,k'⟩,rfl⟩
      · exact .inr ⟨p,⟨hp,k'⟩,rfl⟩
    · rintro (⟨p,⟨hp,k⟩,rfl⟩|⟨p,⟨hp,k⟩,rfl⟩)
      · exact (lit_gap h.discrete E hp).trans_le k
      · exact (lit_gap h.discrete E hp).trans_le k
  · refine disjoint_left.mpr ?_
    rintro _ ⟨p,⟨hp,_⟩,rfl⟩ ⟨q,⟨hq,_⟩,e⟩
    exact Bool.false_ne_true (lit_unique h.discrete E hp hq e.symm).1

/-- The area within distance `t` is at most `2 L sinh t`. -/
theorem near_cap (h : Closed S) (E : Embedded G [i]) {t : ℝ} (ht : 0 ≤ t) :
    (h.area G.loops).real {x | gap G [i] x ≤ t} ≤ 2*l i*Real.sinh t := by
  have sh := Real.sinh_nonneg_iff.mpr ht
  have lp := (G.positive i).le
  have b (b : Bool) : ∫⁻ s, beam G i b t s ≤ ENNReal.ofReal (l i*Real.sinh t) := by
    refine (lintegral_mono (beam_le b ht)).trans_eq ?_
    rw [lintegral_indicator measurableSet_Ico,lintegral_const,Measure.restrict_apply_univ,Real.volume_Ico,sub_zero,
      ←ENNReal.ofReal_mul sh,mul_comm]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [near_area h E]
  refine (add_le_add (b false) (b true)).trans_eq ?_
  rw [←ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- The area within distance `t`, divided by `sinh t`, does not increase. -/
theorem near_ratio (h : Closed S) (E : Embedded G [i]) {u t : ℝ} (hu : 0 < u) (ut : u ≤ t) :
    (h.area G.loops).real {x | gap G [i] x ≤ t}*Real.sinh u ≤ (h.area G.loops).real {x | gap G [i] x ≤ u}*Real.sinh t := by
  haveI := h.finite G.loops
  have s0 := Real.sinh_nonneg_iff.mpr hu.le
  have t0 := Real.sinh_nonneg_iff.mpr (hu.le.trans ut)
  have key : h.area G.loops {x | gap G [i] x ≤ t}*ENNReal.ofReal (Real.sinh u) ≤ h.area G.loops {x | gap G [i] x ≤ u}*ENNReal.ofReal (Real.sinh t) := by
    rw [near_area h E,near_area h E,add_mul,add_mul]
    have b (b : Bool) : (∫⁻ s, beam G i b t s)*ENNReal.ofReal (Real.sinh u) ≤ (∫⁻ s, beam G i b u s)*ENNReal.ofReal (Real.sinh t) := by
      rw [←lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,←lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono (beam_ratio b hu ut)
    exact add_le_add (b false) (b true)
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top) key
  rwa [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal s0,ENNReal.toReal_ofReal t0] at this

#print axioms near_cap
#print axioms near_ratio
end
end Klein.Fuchs
