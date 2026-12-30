import NRays
import NCompetitor

/-! # Stopping times of the normal rays
The boundary of one colour, the time at which each normal ray is stopped, and the
equality of the area of the visible rays with the area near the curves. -/
namespace Klein.Fuchs
open MeasureTheory Set Topology Filter
open scoped Pointwise ENNReal NNReal
open Primitive Primitive.Lifted Darts.Project Pants.Weave.Paving Riemann
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

variable {S : SurfaceGroup} {l : ℕ → ℝ} (G : Geodesics S l) (c : Primitive.L)

/-- One signed side of every curve. -/
def Signs (sg : ℕ → ℝ) : Prop := ∀ i, sg i = 1 ∨ sg i = -1

/-- The point at time `t` on the ray numbered `y`: the whole part of `y` is the
curve and the fractional part is the position on it. -/
def footAt (sg : ℕ → ℝ) (p : ℝ × ℝ) : S.Point :=
  S.project (push G ⌊p.2⌋₊ (sg ⌊p.2⌋₊) (p.1,(p.2-⌊p.2⌋₊)*l ⌊p.2⌋₊))

def lengthOn : Measure ℝ := ∑ i ∈ c.toFinset, (volume.restrict (Ico 0 (l i))).map fun s => (i:ℝ)+s/l i

def stopAt (sg : ℕ → ℝ) (y : ℝ) : ℝ := sSup {t | t ∈ Icc (0:ℝ) 1 ∧ ⌊y⌋₊ ∈ c ∧ gap G c (footAt G sg (t,y)) = t}

include G in
theorem code_floor (i : ℕ) {s : ℝ} (hs : s ∈ Ico 0 (l i)) : ⌊(i:ℝ)+s/l i⌋₊ = i := by
  have p := G.positive i
  rw [Nat.floor_eq_iff (by have := div_nonneg hs.1 p.le; positivity)]
  exact ⟨by linarith [div_nonneg hs.1 p.le],by linarith [(div_lt_one p).mpr hs.2]⟩

theorem foot_code (sg : ℕ → ℝ) (i : ℕ) (t : ℝ) {s : ℝ} (hs : s ∈ Ico 0 (l i)) :
    footAt G sg (t,(i:ℝ)+s/l i) = S.project (push G i (sg i) (t,s)) := by
  simp only [footAt,code_floor G i hs]
  rw [add_sub_cancel_left,div_mul_cancel₀ _ (G.positive i).ne']

theorem push_project (i : ℕ) (σ : ℝ) (p : V) : S.project (push G i σ p) = S.cls (spot G i (σ*Real.sinh p.1) p.2) :=
  slide_project G i _

theorem foot_measurable (sg : ℕ → ℝ) : Measurable (footAt G sg) := by
  let F : (ℝ × ℝ) × ℕ → S.Point := fun q => S.project (push G q.2 (sg q.2) (q.1.1,(q.1.2-q.2)*l q.2))
  have a : Measurable F := by
    refine measurable_from_prod_countable fun n => ?_
    have k : Continuous fun x : ℝ × ℝ => ((x.1,(x.2-n)*l n) : V) :=
      continuous_fst.prodMk ((continuous_snd.sub continuous_const).mul continuous_const)
    exact (S.project_cont.comp ((push_cont G n (sg n)).comp k)).measurable
  have b : Measurable fun p : ℝ × ℝ => (p,⌊p.2⌋₊) := measurable_id.prodMk (Nat.measurable_floor.comp measurable_snd)
  have e : footAt G sg = F ∘ fun p : ℝ × ℝ => (p,⌊p.2⌋₊) := by funext p; simp only [footAt,F,Function.comp_apply]
  rw [e]; exact a.comp b

variable {G c}

theorem stop_before (h : S.Discrete) (E : Embedded G c) {sg : ℕ → ℝ} (hsg : Signs sg) {t y : ℝ} (h0 : 0 ≤ t) (ht : t < stopAt G c sg y) :
    ⌊y⌋₊ ∈ c ∧ ∃ u, t < u ∧ u ≤ 1 ∧ ∀ r, 0 ≤ r → r ≤ u → gap G c (footAt G sg (r,y)) = r := by
  have ne : {t | t ∈ Icc (0:ℝ) 1 ∧ ⌊y⌋₊ ∈ c ∧ gap G c (footAt G sg (t,y)) = t}.Nonempty := by
    by_contra n
    rw [stopAt,not_nonempty_iff_eq_empty.mp n,Real.sSup_empty] at ht
    exact absurd h0 (not_le.mpr ht)
  obtain ⟨u,⟨hu,hc,g⟩,lt⟩ := exists_lt_of_lt_csSup ne ht
  refine ⟨hc,u,lt,hu.2,fun r r0 ru => ?_⟩
  rw [footAt,push_project] at g ⊢
  have := star_gap h E hc (hsg _) (Real.sinh_nonneg_iff.mpr r0) (Real.sinh_le_sinh.mpr ru) (by rw [Real.arsinh_sinh]; exact g)
  rwa [Real.arsinh_sinh] at this

theorem stop_after {sg : ℕ → ℝ} {t y : ℝ} (hc : ⌊y⌋₊ ∈ c) (ht : t ∈ Icc (0:ℝ) 1) (g : gap G c (footAt G sg (t,y)) = t) :
    t ≤ stopAt G c sg y := le_csSup ⟨1,fun _ h => h.1.2⟩ ⟨ht,hc,g⟩

theorem stop_measurable (h : S.Discrete) (E : Embedded G c) {sg : ℕ → ℝ} (hsg : Signs sg) : Measurable (stopAt G c sg) := by
  by_cases hc : c = []
  · have : stopAt G c sg = fun _ => 0 := by funext y; simp [stopAt,hc]
    rw [this]; exact measurable_const
  refine measurable_of_Ioi fun t => ?_
  rcases lt_or_le t 0 with n|p
  · have : stopAt G c sg ⁻¹' Ioi t = univ := by
      refine eq_univ_of_forall fun y => lt_of_lt_of_le n (Real.sSup_nonneg ?_)
      exact fun _ h => h.1.1
    rw [this]; exact .univ
  have : stopAt G c sg ⁻¹' Ioi t = ⋃ q : ℚ, {y | t < q ∧ (q:ℝ) ≤ 1 ∧ ⌊y⌋₊ ∈ c ∧ gap G c (footAt G sg (q,y)) = q} := by
    ext y
    simp only [mem_preimage,mem_Ioi,mem_iUnion,mem_setOf_eq]
    constructor
    · intro k
      obtain ⟨hy,u,tu,u1,g⟩ := stop_before h E hsg p k
      obtain ⟨q,h1,h2⟩ := exists_rat_btwn tu
      exact ⟨q,h1,h2.le.trans u1,hy,g q (p.trans h1.le) h2.le⟩
    · rintro ⟨q,h1,h2,hy,g⟩
      exact h1.trans_le (stop_after hy ⟨p.trans h1.le,h2⟩ g)
  rw [this]
  refine .iUnion fun q => ?_
  have a : MeasurableSet {y : ℝ | ⌊y⌋₊ ∈ c} := Nat.measurable_floor (.of_discrete (s := {n | n ∈ c}))
  have b : MeasurableSet {y : ℝ | gap G c (footAt G sg (q,y)) = q} :=
    ((gap_cont h hc).measurable.comp ((foot_measurable G sg).comp measurable_prodMk_left)) (measurableSet_singleton (q:ℝ))
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter (a.inter b))

/-! ### The visible rays -/
variable (G c)

/-- The visible part of the rays of the `i`-th curve. -/
def seen (sg : ℕ → ℝ) (i : ℕ) : Set V := {p | p.1 ∈ Ioc (0:ℝ) 0.9 ∧ p.2 ∈ Ico 0 (l i) ∧ p.1 < stopAt G c sg ((i:ℝ)+p.2/l i)}

variable {G c}

theorem seen_measurable (h : S.Discrete) (E : Embedded G c) {sg : ℕ → ℝ} (hsg : Signs sg) (i : ℕ) : MeasurableSet (seen G c sg i) := by
  have b : Measurable fun p : V => (i:ℝ)+p.2/l i := (measurable_snd.div_const (l i)).const_add (i:ℝ)
  have a := (stop_measurable h E hsg).comp b
  exact (measurable_fst measurableSet_Ioc).inter ((measurable_snd measurableSet_Ico).inter (measurableSet_lt measurable_fst a))

theorem seen_gap (h : S.Discrete) (E : Embedded G c) {sg : ℕ → ℝ} (hsg : Signs sg) {i : ℕ} {p : V} (hp : p ∈ seen G c sg i) :
    ∃ u, p.1 < u ∧ ∀ r, 0 ≤ r → r ≤ u → gap G c (S.project (push G i (sg i) (r,p.2))) = r := by
  obtain ⟨_,u,a,_,g⟩ := stop_before h E hsg hp.1.1.le hp.2.2
  refine ⟨u,a,fun r r0 ru => ?_⟩
  rw [←foot_code G sg i r hp.2.1]; exact g r r0 ru

theorem seen_unique (h : S.Discrete) (E : Embedded G c) {sg : ℕ → ℝ} (hsg : Signs sg) {i j : ℕ} (hi : i ∈ c) (hj : j ∈ c)
    {p q : V} (hp : p ∈ seen G c sg i) (hq : q ∈ seen G c sg j)
    (e : S.project (push G i (sg i) p) = S.project (push G j (sg j) q)) : i = j ∧ p = q := by
  obtain ⟨t,s⟩ := p
  obtain ⟨r,z⟩ := q
  obtain ⟨u,tu,gu⟩ := seen_gap h E hsg hp
  obtain ⟨w,rw,gw⟩ := seen_gap h E hsg hq
  have t0 : 0 < t := hp.1.1
  have r0 : 0 < r := hq.1.1
  have tr : t = r := by rw [←gu t t0.le tu.le,e]; exact gw r r0.le rw.le
  subst tr
  have near := gu u (t0.trans tu).le le_rfl
  simp only [push_project] at near e
  obtain ⟨γ,hγ⟩ := S.cls_eq.mp e
  have k : γ • spot G i (sg i*Real.sinh t) s = spot G j (sg j*Real.sinh t) z := Subtype.ext hγ
  have sh := Real.sinh_pos_iff.mpr t0
  obtain ⟨rfl,n,rfl⟩ := star E hi (hsg i) sh (Real.sinh_lt_sinh.mpr tu) (by rw [Real.arsinh_sinh]; exact near) hj γ
    (by rw [k]; exact (far_spot j (hsg j) sh.le z).le)
  rw [spot_shift] at k
  have f := (spot_inj G k).2
  have zs := hq.2.1
  have ss := hp.2.1
  simp only at zs ss
  have lp := G.positive i
  have n0 : n = 0 := by
    have a : (n:ℝ)*l i < 1*l i := by linarith [zs.2,ss.1]
    have b : (-1:ℝ)*l i < n*l i := by linarith [zs.1,ss.2]
    have a' : (n:ℝ) < 1 := lt_of_mul_lt_mul_right a lp.le
    have b' : (-1:ℝ) < n := lt_of_mul_lt_mul_right b lp.le
    have a'' : n < 1 := by exact_mod_cast a'
    have b'' : -1 < n := by exact_mod_cast b'
    omega
  refine ⟨rfl,Prod.ext rfl ?_⟩
  change s = z
  rw [←f,n0]; simp

/-! ### Sides -/
variable {side : S.Point → Bool}

theorem Colour.along (C : Colour G c side) {f : ℝ → S.Point} (hf : Continuous f) {a : ℝ} (ha : 0 < a)
    (o : ∀ x ∈ Ioc 0 a, f x ∈ offCut G c) {e : Bool} (near : ∀ᶠ x in 𝓝[>] (0:ℝ), side (f x) = e) : side (f a) = e := by
  have k : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 a := Ioo_mem_nhdsGT ha
  obtain ⟨x,hx,x0,xa⟩ := (near.and k).exists
  rw [←hx]
  refine C.connected (isPreconnected_Ioc.image f hf.continuousOn) ?_ (mem_image_of_mem f (show a ∈ Ioc 0 a from ⟨ha,le_rfl⟩))
    (mem_image_of_mem f (show x ∈ Ioc 0 a from ⟨x0,xa.le⟩))
  rintro _ ⟨r,hr,rfl⟩; exact o r hr

theorem ray_cont (i : ℕ) (σ s : ℝ) : Continuous fun x => S.cls (spot G i (σ*x) s) := by
  have b : Continuous fun x : ℝ => √(1+(σ*x)^2) := by fun_prop
  have k : Continuous fun x : ℝ => ((√(1+(σ*x)^2)*Real.cosh s,√(1+(σ*x)^2)*Real.sinh s,σ*x) : Space) :=
    (b.mul continuous_const).prodMk ((b.mul continuous_const).prodMk (continuous_const.mul continuous_id))
  have a : Continuous fun x : ℝ => spot G i (σ*x) s := ((G.pose i).continuous.comp k).subtype_mk _
  exact S.cls_cont.comp a

/-- The colour along a ray whose foot is nearest. -/
theorem ray_side (C : Colour G c side) (h : S.Discrete) (E : Embedded G c) {i : ℕ} (hi : i ∈ c) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {t s : ℝ}
    (ht : 0 < t) (g : gap G c (S.cls (spot G i (σ*Real.sinh t) s)) = t) {e : Bool}
    (near : ∀ᶠ x in 𝓝[>] (0:ℝ), side (S.cls (spot G i (σ*x) s)) = e) : side (S.cls (spot G i (σ*Real.sinh t) s)) = e := by
  refine C.along (ray_cont i σ s) (Real.sinh_pos_iff.mpr ht) (fun r hr => ?_) near
  apply (gap_pos h (List.ne_nil_of_mem hi)).mp
  rw [star_gap h E hi hσ hr.1.le hr.2 (by rw [Real.arsinh_sinh]; exact g)]
  exact Real.arsinh_pos_iff.mpr hr.1

/-- The signs of the sides of one colour. -/
def Colour.sign (C : Colour G c side) (e : Bool) (i : ℕ) : ℝ := if hi : i ∈ c then (C.bank e i hi).choose else 1

theorem Colour.signs (C : Colour G c side) (e : Bool) : Signs (C.sign e) := by
  intro i
  unfold Colour.sign
  split
  · exact (C.bank e i ‹_›).choose_spec.1
  · exact .inl rfl

theorem Colour.sign_near (C : Colour G c side) (e : Bool) {i : ℕ} (hi : i ∈ c) (s : ℝ) : ∀ᶠ x in 𝓝[>] (0:ℝ),
    side (S.cls (spot G i (C.sign e i*x) s)) = e ∧ side (S.cls (spot G i (-C.sign e i*x) s)) = !e := by
  rw [Colour.sign,dif_pos hi]; exact (C.bank e i hi).choose_spec.2 s

variable (G c side) in
/-- The part of one colour near the curves. -/
def strip (e : Bool) : Set S.Point := {x | side x = e ∧ gap G c x ≤ 0.9}

theorem seen_strip (C : Colour G c side) (h : S.Discrete) (E : Embedded G c) (e : Bool) {i : ℕ} (hi : i ∈ c) {p : V}
    (hp : p ∈ seen G c (C.sign e) i) : S.project (push G i (C.sign e i) p) ∈ strip G c side e := by
  obtain ⟨u,a,g⟩ := seen_gap h E (C.signs e) hp
  have k := g p.1 hp.1.1.le a.le
  refine ⟨?_,k.trans_le hp.1.2⟩
  rw [push_project]
  refine ray_side C h E hi (C.signs e i) hp.1.1 ?_ ((C.sign_near e hi p.2).mono fun _ h => h.1)
  rw [push_project] at k; exact k

/-- The rays at their stopping times. -/
def edge (G : Geodesics S l) (c : Primitive.L) (sg : ℕ → ℝ) (i : ℕ) : Set V := {p | p.1 = 0 ∨ p.1 = stopAt G c sg ((i:ℝ)+p.2/l i)}

theorem edge_null (h : S.Discrete) (E : Embedded G c) {sg : ℕ → ℝ} (hsg : Signs sg) (i : ℕ) : (volume : Measure V) (edge G c sg i) = 0 := by
  have key {g : ℝ → ℝ} (hg : Measurable g) : (volume : Measure V) {p : V | p.1 = g p.2} = 0 := by
    have m : MeasurableSet {p : V | p.1 = g p.2} := measurableSet_eq_fun measurable_fst (hg.comp measurable_snd)
    rw [Measure.volume_eq_prod,Measure.prod_apply_symm m]
    refine (lintegral_congr fun s => ?_).trans lintegral_zero
    have : (fun x => (x,s)) ⁻¹' {p : V | p.1 = g p.2} = {g s} := by ext x; simp
    rw [this]; exact Real.volume_singleton
  refine measure_union_null (key (g := fun _ => 0) measurable_const) (key (g := fun s => stopAt G c sg ((i:ℝ)+s/l i)) ?_)
  exact (stop_measurable h E hsg).comp ((measurable_id.div_const (l i)).const_add (i:ℝ))

theorem plane_null {A : Set V} (z : SurfaceGroup.skyArea A = 0) : (volume : Measure V) A = 0 := by
  refine withDensity_absolutelyContinuous' (μ := (volume : Measure V)) (f := Spline.Deck.Patches.weight)
    Spline.Deck.Patches.measurable_weight.aemeasurable (.of_forall fun p => ?_) z
  unfold Spline.Deck.Patches.weight Spline.Deck.density
  refine (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr ?_)).ne'
  have d : 0 < 1+p.1^2+p.2^2 := by positivity
  have : (1-p.1^2/(1+p.1^2+p.2^2))*(1-p.2^2/(1+p.1^2+p.2^2))-(p.1*p.2/(1+p.1^2+p.2^2))^2 = 1/(1+p.1^2+p.2^2) := by
    field_simp; ring
  change 0 < (1-p.1^2/(1+p.1^2+p.2^2))*(1-p.2^2/(1+p.1^2+p.2^2))-(p.1*p.2/(1+p.1^2+p.2^2))^2
  rw [this]; positivity

/-- Almost every point of one colour near the curves lies on exactly one visible ray. -/
theorem seen_cover (C : Colour G c side) (h : Closed S) (hc : c ≠ []) (E : Embedded G c) (e : Bool) :
    ∀ᵐ x ∂h.area G.loops, x ∈ strip G c side e → ∃ i ∈ c, x ∈ S.project '' (push G i (C.sign e i) '' seen G c (C.sign e) i) := by
  apply almost_surface G.loops h
  haveI := h.discrete.plane
  haveI := group_countable S.Δ V
  haveI := G.area_invariant
  have bad : (volume : Measure V) (⋃ i : ℕ, ⋃ γ : S.Δ, (γ • ·) ⁻¹' (push G i (C.sign e i) '' edge G c (C.sign e) i)) = 0 := by
    refine measure_iUnion_null fun i => measure_iUnion_null fun γ => plane_null ?_
    have z : SurfaceGroup.skyArea (push G i (C.sign e i) '' edge G c (C.sign e) i) = 0 := by
      have mE : MeasurableSet (edge G c (C.sign e) i) :=
        (measurableSet_eq_fun measurable_fst measurable_const).union (measurableSet_eq_fun measurable_fst
          ((stop_measurable h.discrete E (C.signs e)).comp ((measurable_snd.div_const (l i)).const_add (i:ℝ))))
      have mp := push_area G i (C.signs e i)
      have mI : MeasurableSet (push G i (C.sign e i) '' edge G c (C.sign e) i) :=
        mE.image_of_continuousOn_injOn (push_cont G i _).continuousOn (push_inj G i (C.signs e i)).injOn
      rw [←mp.measure_preimage mI.nullMeasurableSet,preimage_image_eq _ (push_inj G i (C.signs e i))]
      exact withDensity_absolutelyContinuous _ _ (edge_null h.discrete E (C.signs e) i)
    have mp : MeasurePreserving (fun v : V => γ • v) SurfaceGroup.skyArea SurfaceGroup.skyArea :=
      ⟨(continuous_const_smul γ).measurable,Measure.ext fun T hT => by
        rw [Measure.map_apply (continuous_const_smul _).measurable hT]
        exact measure_preimage_smul_of_nullMeasurableSet hT.nullMeasurableSet _⟩
    exact mp.quasiMeasurePreserving.preimage_null z
  filter_upwards [measure_zero_iff_ae_nmem.mp bad] with v hv ⟨hs,hg⟩
  obtain ⟨i,hi,w,hw,g⟩ := gap_attained (G := G) h.discrete hc (S.project v)
  obtain ⟨γ,hγ⟩ := S.cls_eq.mp hw.symm
  have ew : γ • S.plane v = w := Subtype.ext hγ
  obtain ⟨n,s,hs',en⟩ := spot_period (G := G) i w
  set x := height G i w
  set t := gap G c (S.project v)
  have t0 : 0 ≤ t := gap_nonneg _ _
  have xt : |x| = Real.sinh t := by rw [g,far,Real.sinh_arsinh]
  have plane : (G.axis i^n*γ) • v = slide G i (x,s) := by
    apply S.plane.injective
    rw [S.plane_smul,mul_smul,ew,en,slide,S.plane.apply_symm_apply]
  have proj : S.project v = S.cls (spot G i x s) := by
    rw [←slide_project G i (x,s),←plane]; exact (S.project_eq _ _).mpr ⟨_,rfl⟩
  have no (p : V) (hp : p ∈ edge G c (C.sign e) i) (k : slide G i (x,s) = push G i (C.sign e i) p) : False :=
    hv (mem_iUnion_of_mem i (mem_iUnion_of_mem (G.axis i^n*γ) ⟨p,hp,by rw [←k]; exact plane.symm⟩))
  have tp : 0 < t := by
    refine lt_of_le_of_ne t0 fun z => no (0,s) (.inl rfl) ?_
    rw [←z,Real.sinh_zero] at xt
    rw [push,abs_eq_zero.mp xt]; simp
  have sg : x = C.sign e i*Real.sinh t := by
    have sh := Real.sinh_pos_iff.mpr tp
    have two : x = C.sign e i*Real.sinh t ∨ x = -C.sign e i*Real.sinh t := by
      rcases abs_choice x with a|a <;> rcases C.signs e i with b|b <;> rw [b] <;> [left;right;right;left] <;> linarith
    refine two.resolve_right fun k => ?_
    have ns : -C.sign e i = 1 ∨ -C.sign e i = -1 := by rcases C.signs e i with b|b <;> simp [b]
    have := ray_side C h.discrete E hi ns tp (s := s) (by rw [←k,←proj]) ((C.sign_near e hi s).mono fun _ h => h.2)
    rw [←k,←proj,hs] at this
    cases e <;> simp at this
  have pj : S.project (push G i (C.sign e i) (t,s)) = S.project v := by rw [push_project,proj,sg]
  have le : t ≤ stopAt G c (C.sign e) ((i:ℝ)+s/l i) := by
    refine stop_after (by rw [code_floor G i hs']; exact hi) ⟨t0,by change t ≤ 0.9 at hg; linarith⟩ ?_
    rw [foot_code G _ i t hs',pj]
  refine ⟨i,hi,_,⟨(t,s),⟨⟨tp,hg⟩,hs',lt_of_le_of_ne le fun k => no (t,s) (.inr k) ?_⟩,rfl⟩,pj⟩
  rw [push,sg]

#print axioms seen_unique
#print axioms seen_cover
end
end Klein.Fuchs
