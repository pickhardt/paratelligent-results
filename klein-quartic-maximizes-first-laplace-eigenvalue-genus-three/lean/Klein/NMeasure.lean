import NFuchs
import CRVolume
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! # The area of a competitor
A free properly discontinuous action has a Borel fundamental domain. The
hyperbolic area of the plane therefore descends to the surface, and the
projection preserves area on every compact set on which it is injective. -/
namespace Klein.Fuchs
open MeasureTheory Set Topology
open scoped Pointwise ENNReal
noncomputable section
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

section General
variable {G V : Type*} [Group G] [TopologicalSpace V] [T2Space V] [LocallyCompactSpace V]
  [SecondCountableTopology V] [MulAction G V] [ContinuousConstSMul G V] [ProperlyDiscontinuousSMul G V]

theorem small_open (free : ∀ (γ : G) (p : V), γ • p = p → γ = 1) (x : V) :
    ∃ U : Set V, IsOpen U ∧ x ∈ U ∧ ∀ γ : G, γ ≠ 1 → ∀ p ∈ U, γ • p ∉ U := by
  obtain ⟨K,hK,hx⟩ := exists_compact_mem_nhds x
  let F := {γ : G | ((γ • ·) '' K) ∩ K ≠ ∅}
  have hF : F.Finite := ProperlyDiscontinuousSMul.finite_disjoint_inter_image hK hK
  have sep (γ : G) (h : γ ≠ 1) : ∃ U : Set V, IsOpen U ∧ x ∈ U ∧ ∀ p ∈ U, γ • p ∉ U := by
    obtain ⟨A,B,hA,hB,ha,hb,d⟩ := t2_separation (fun e => h (free γ x e))
    refine ⟨B ∩ (γ • ·) ⁻¹' A,hB.inter (hA.preimage (continuous_const_smul γ)),⟨hb,ha⟩,fun p hp hq => ?_⟩
    exact disjoint_left.mp d hp.2 hq.1
  choose! U hU mU sU using sep
  refine ⟨interior K ∩ ⋂ γ ∈ F \ {1},U γ,isOpen_interior.inter ((hF.subset diff_subset).isOpen_biInter fun γ h => hU γ h.2),
    ⟨mem_interior_iff_mem_nhds.mpr hx,mem_iInter₂.mpr fun γ h => mU γ h.2⟩,fun γ h p hp hq => ?_⟩
  have m : γ ∈ F := by
    have : γ • p ∈ ((γ • ·) '' K) ∩ K := ⟨⟨p,interior_subset hp.1,rfl⟩,interior_subset hq.1⟩
    exact Nonempty.ne_empty ⟨_,this⟩
  exact sU γ h p (mem_iInter₂.mp hp.2 γ ⟨m,h⟩) (mem_iInter₂.mp hq.2 γ ⟨m,h⟩)

/-- A free properly discontinuous group is countable. -/
theorem group_countable (G V : Type*) [Group G] [TopologicalSpace V] [LocallyCompactSpace V]
    [SecondCountableTopology V] [MulAction G V] [ProperlyDiscontinuousSMul G V] [Nonempty V] : Countable G := by
  obtain ⟨x⟩ := ‹Nonempty V›
  let K := compactCovering V
  have c : (univ : Set G) ⊆ ⋃ n, {γ : G | ((γ • ·) '' {x}) ∩ K n ≠ ∅} := by
    intro γ _
    have : γ • x ∈ ⋃ n, K n := by rw [iUnion_compactCovering]; trivial
    obtain ⟨n,hn⟩ := mem_iUnion.mp this
    exact mem_iUnion.mpr ⟨n,Nonempty.ne_empty ⟨γ • x,⟨x,rfl,rfl⟩,hn⟩⟩
  exact countable_univ_iff.mp ((countable_iUnion fun n =>
    (ProperlyDiscontinuousSMul.finite_disjoint_inter_image isCompact_singleton (isCompact_compactCovering V n)).countable).mono c)

variable [MeasurableSpace V] [BorelSpace V]

/-- A Borel set meeting every orbit exactly once. -/
theorem domain_exists (free : ∀ (γ : G) (p : V), γ • p = p → γ = 1) [Nonempty V] :
    ∃ D : Set V, MeasurableSet D ∧ ∀ x : V, ∃! γ : G, γ • x ∈ D := by
  haveI := group_countable G V
  choose U hU mU sU using small_open free
  obtain ⟨s,hs,cs⟩ := TopologicalSpace.countable_cover_nhds fun x => (hU x).mem_nhds (mU x)
  have ne : s.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    subst h
    simp only [mem_empty_iff_false,iUnion_of_empty,iUnion_empty] at cs
    exact (empty_ne_univ cs).elim
  obtain ⟨e,he⟩ := hs.exists_eq_range ne
  let W n := U (e n)
  have cover (x : V) : ∃ n, ∃ γ : G, γ • x ∈ W n := by
    have : x ∈ ⋃ y ∈ s, U y := by rw [cs]; trivial
    obtain ⟨y,hy,h⟩ := mem_iUnion₂.mp this
    rw [he] at hy
    obtain ⟨n,rfl⟩ := hy
    exact ⟨n,1,by rwa [one_smul]⟩
  let D := ⋃ n, W n \ ⋃ m : Fin n, ⋃ γ : G, (fun p : V => γ • p) ⁻¹' W m
  refine ⟨D,.iUnion fun n => (hU _).measurableSet.diff (.iUnion fun m => .iUnion fun γ =>
    ((hU _).preimage (continuous_const_smul γ)).measurableSet),fun x => ?_⟩
  classical
  have key (γ : G) (h : γ • x ∈ D) : γ • x ∈ W (Nat.find (cover x)) := by
    obtain ⟨n,hn,out⟩ := mem_iUnion.mp h
    have a : Nat.find (cover x) ≤ n := Nat.find_min' _ ⟨γ,hn⟩
    rcases a.lt_or_eq with b|b
    · obtain ⟨δ,hδ⟩ := Nat.find_spec (cover x)
      refine (out (mem_iUnion.mpr ⟨⟨Nat.find (cover x),b⟩,mem_iUnion.mpr ⟨δ*γ⁻¹,?_⟩⟩)).elim
      change (δ*γ⁻¹) • γ • x ∈ W (Nat.find (cover x))
      rwa [mul_smul,inv_smul_smul]
    · rwa [b]
  obtain ⟨γ,hγ⟩ := Nat.find_spec (cover x)
  refine ⟨γ,mem_iUnion.mpr ⟨_,hγ,fun h => ?_⟩,fun δ hδ => ?_⟩
  · obtain ⟨m,h⟩ := mem_iUnion.mp h
    obtain ⟨δ,h⟩ := mem_iUnion.mp h
    exact Nat.find_min (cover x) m.isLt ⟨δ*γ,by rw [mul_smul]; exact h⟩
  · refine by_contra fun bad => ?_
    have n : δ*γ⁻¹ ≠ 1 := fun h => bad (mul_inv_eq_one.mp h)
    refine sU _ _ n _ hγ ?_
    rw [mul_smul,inv_smul_smul]
    exact key δ hδ

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- The projection preserves the descended measure wherever it is injective. -/
theorem descended [Countable G] {m : Measure V} [SMulInvariantMeasure G V m]
    {D : Set V} (hD : MeasureTheory.IsFundamentalDomain G D m) (mD : MeasurableSet D) {q : V → X} (hq : Continuous q)
    (orbit : ∀ p r, q p = q r ↔ ∃ γ : G, γ • p = r) (free : ∀ (γ : G) (p : V), γ • p = p → γ = 1)
    {K : Set V} (hK : IsCompact K) (inj : InjOn q K) :
    (Measure.map q (m.restrict D)).restrict (q '' K) = Measure.map q (m.restrict K) := by
  have mI : MeasurableSet (q '' K) := (hK.image hq).measurableSet
  ext T hT
  rw [Measure.restrict_apply hT,Measure.map_apply hq.measurable (hT.inter mI),Measure.map_apply hq.measurable hT,
    Measure.restrict_apply (hq.measurable (hT.inter mI)),Measure.restrict_apply (hq.measurable hT)]
  letI : MeasurableSpace G := ⊤
  haveI : MeasurableSMul G V :=
    { measurable_const_smul := fun γ => (continuous_const_smul γ).measurable
      measurable_smul_const := fun _ => measurable_from_top }
  set E := q ⁻¹' T ∩ K
  have mE : MeasurableSet E := (hq.measurable hT).inter hK.measurableSet
  have e : q ⁻¹' (T ∩ q '' K) ∩ D = ⋃ γ : G, γ • E ∩ D := by
    ext p
    simp only [mem_inter_iff,mem_preimage,mem_iUnion,mem_smul_set]
    constructor
    · rintro ⟨⟨a,k,hk,h⟩,d⟩
      obtain ⟨γ,g⟩ := (orbit k p).mp h
      exact ⟨γ,⟨k,⟨by change q k ∈ T; rwa [h],hk⟩,g⟩,d⟩
    · rintro ⟨γ,⟨k,⟨a,hk⟩,g⟩,d⟩
      have h : q k = q p := (orbit k p).mpr ⟨γ,g⟩
      exact ⟨⟨h ▸ a,k,hk,h⟩,d⟩
  rw [e,hD.measure_eq_tsum E,measure_iUnion]
  · intro γ δ n
    refine disjoint_left.mpr ?_
    rintro p ⟨⟨k,⟨_,hk⟩,g⟩,_⟩ ⟨⟨j,⟨_,hj⟩,h⟩,_⟩
    have g' : γ • k = p := g
    have h' : δ • j = p := h
    have a : k = j := inj hk hj (((orbit k p).mpr ⟨γ,g'⟩).trans ((orbit j p).mpr ⟨δ,h'⟩).symm)
    subst a
    apply n
    have : (δ⁻¹*γ) • k = k := by rw [mul_smul,g',←h',inv_smul_smul]
    exact (inv_mul_eq_one.mp (free _ _ this)).symm
  · intro γ
    exact (mE.const_smul γ).inter mD
end General

/-! ### The plane of the surface -/
open Primitive Primitive.Lifted Darts.Project Pants.Weave.Paving Riemann
open Spline.Axis (time)
open Spline.Deck.Patches (weight measurable_weight)

namespace SurfaceGroup
variable (S : SurfaceGroup)

theorem time_upper (p : V) : upper (time p,p) := by
  refine ⟨?_,?_⟩
  · change time p*time p-(p.1*p.1+p.2*p.2) = 1
    rw [time,Real.mul_self_sqrt (by positivity)]; ring
  · change 0 < Real.sqrt _
    positivity

theorem time_cont : Continuous (time : V → ℝ) := by unfold time; fun_prop

/-- The plane, as coordinates of the hyperboloid centred at the origin. -/
def plane : V ≃ₜ Sky where
  toFun p := ⟨S.F (Homology.origin S) (time p,p),((S.F_lorentz _).time _).mpr (time_upper p)⟩
  invFun z := ((S.F (Homology.origin S)).symm z.val).2
  left_inv p := by simp
  right_inv z := by
    apply Subtype.ext
    change S.F _ (time ((S.F (Homology.origin S)).symm z.val).2,((S.F (Homology.origin S)).symm z.val).2) = z.val
    rw [time_eq (((S.F_lorentz _).symm.time _).mpr z.property)]
    exact (S.F _).apply_symm_apply _
  continuous_toFun := ((S.F _).continuous.comp (time_cont.prodMk continuous_id)).subtype_mk _
  continuous_invFun := continuous_snd.comp ((S.F _).symm.continuous.comp continuous_subtype_val)

instance action : MulAction S.Δ V where
  smul γ p := S.plane.symm (γ • S.plane p)
  one_smul p := by change S.plane.symm ((1:S.Δ) • S.plane p) = p; rw [one_smul,S.plane.symm_apply_apply]
  mul_smul γ δ p := by
    change S.plane.symm ((γ*δ) • S.plane p) = S.plane.symm (γ • S.plane (S.plane.symm (δ • S.plane p)))
    rw [S.plane.apply_symm_apply,mul_smul]

theorem plane_smul (γ : S.Δ) (p : V) : S.plane (γ • p) = γ • S.plane p := S.plane.apply_symm_apply _

instance sky_smul : ContinuousConstSMul S.Δ Sky := ⟨fun γ => (γ.val.continuous.comp continuous_subtype_val).subtype_mk _⟩
instance plane_const : ContinuousConstSMul S.Δ V :=
  ⟨fun γ => S.plane.symm.continuous.comp ((continuous_const_smul γ).comp S.plane.continuous)⟩

/-- Discreteness: only finitely many elements move a compact set to meet another. -/
def Discrete : Prop := ∀ K J : Set Sky, IsCompact K → IsCompact J → {γ : S.Δ | ((γ • ·) '' K) ∩ J ≠ ∅}.Finite

theorem Discrete.plane {S : SurfaceGroup} (h : S.Discrete) : ProperlyDiscontinuousSMul S.Δ V := by
  refine ⟨fun {K J} hK hJ => (h _ _ (hK.image S.plane.continuous) (hJ.image S.plane.continuous)).subset ?_⟩
  intro γ hγ
  obtain ⟨_,⟨k,hk,rfl⟩,hj⟩ := nonempty_iff_ne_empty.mpr hγ
  exact Nonempty.ne_empty ⟨S.plane (γ • k),⟨S.plane k,⟨k,hk,rfl⟩,(S.plane_smul γ k).symm⟩,⟨_,hj,rfl⟩⟩

/-- Hyperbolic area. -/
def skyArea : Measure V := volume.withDensity weight

/-- The projection of the plane onto the surface. -/
def project (p : V) : S.Point := S.cls (S.plane p)

theorem project_eq (p r : V) : S.project p = S.project r ↔ ∃ γ : S.Δ, γ • p = r := by
  refine S.cls_eq.trans (exists_congr fun γ => ?_)
  rw [←S.plane.injective.eq_iff,plane_smul]
  exact (Subtype.ext_iff (a1 := γ • S.plane p)).symm

theorem project_onto : Function.Surjective S.project := by
  intro x
  exact ⟨S.plane.symm (S.rep x),by rw [project,S.plane.apply_symm_apply,S.cls_rep]⟩

instance topology : TopologicalSpace S.Point := inferInstanceAs (TopologicalSpace (Quotient (MulAction.orbitRel S.Δ Sky)))
theorem cls_cont : Continuous S.cls := continuous_quotient_mk'
theorem cls_open : IsOpenMap S.cls := isOpenMap_quotient_mk'_mul
theorem project_cont : Continuous S.project := S.cls_cont.comp S.plane.continuous
theorem project_open : IsOpenMap S.project := S.cls_open.comp S.plane.isOpenMap
instance borel : MeasurableSpace S.Point := _root_.borel _
instance borelSpace : BorelSpace S.Point := ⟨rfl⟩
end SurfaceGroup

/-! ### The surface as a measure space -/
namespace Loops
variable {S : SurfaceGroup} {l : ℕ → ℝ} (G : Loops S l)

def chart : Spline.Deck.Patches.Frame G.cover where
  origin := Homology.origin S
  R := ContinuousLinearEquiv.refl ℝ V
  orthogonal _ _ := rfl

/-- An element of the group in coordinates centred at the origin. -/
def rotate (_ : Loops S l) (γ : S.Δ) : Motion :=
  motionOf (((S.F_lorentz (Homology.origin S)).trans (S.lorentz _ γ.property)).trans (S.F_lorentz (Homology.origin S)).symm)

theorem smul_shift (γ : S.Δ) (p : V) : γ • p = Riemann.shift G.chart (G.rotate γ) p := rfl

theorem chart_map : G.chart.map = S.project := by
  funext p
  exact G.proj_eq _ (SurfaceGroup.time_upper p)

include G in
theorem free_plane (γ : S.Δ) (p : V) (h : γ • p = p) : γ = 1 := by
  apply G.free γ (S.plane p).property
  have := congrArg (fun q => (S.plane q).val) h
  simpa only [S.plane_smul] using this

/-- A bijective motion of the plane preserves area. -/
theorem shift_area (F : Motion) (onto : Function.Surjective (Riemann.shift G.chart F)) {T : Set V} (hT : MeasurableSet T) :
    SurfaceGroup.skyArea (Riemann.shift G.chart F ⁻¹' T) = SurfaceGroup.skyArea T := by
  letI : Measure.IsAddHaarMeasure (volume : Measure V) := by
    rw [Measure.volume_eq_prod ℝ ℝ]; infer_instance
  have mE := (cont G.chart F).measurable hT
  have im : Riemann.shift G.chart F '' (Riemann.shift G.chart F ⁻¹' T) = T := image_preimage_eq T onto
  rw [SurfaceGroup.skyArea,withDensity_apply _ mE,withDensity_apply _ hT]
  conv_rhs => rw [←im]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume mE
    (fun p _ => (deriv_shift G.chart F p).hasFDerivWithinAt) (inj G.chart F).injOn]
  simp only [jacobian]

include G in
theorem area_invariant : SMulInvariantMeasure S.Δ V SurfaceGroup.skyArea :=
  ⟨fun γ _ hT => G.shift_area (G.rotate γ) (MulAction.surjective γ) hT⟩
end Loops

namespace Geodesics
variable {S : SurfaceGroup} {l : ℕ → ℝ} (G : Geodesics S l)
abbrev chart : Spline.Deck.Patches.Frame G.cover := G.loops.chart
abbrev rotate (γ : S.Δ) : Motion := G.loops.rotate γ
theorem smul_shift (γ : S.Δ) (p : V) : γ • p = Riemann.shift G.chart (G.rotate γ) p := rfl
theorem chart_map : G.chart.map = S.project := G.loops.chart_map
include G in
theorem free_plane (γ : S.Δ) (p : V) (h : γ • p = p) : γ = 1 := G.loops.free_plane γ p h
theorem shift_area (F : Motion) (onto : Function.Surjective (Riemann.shift G.chart F)) {T : Set V} (hT : MeasurableSet T) :
    SurfaceGroup.skyArea (Riemann.shift G.chart F ⁻¹' T) = SurfaceGroup.skyArea T := G.loops.shift_area F onto hT
include G in
theorem area_invariant : SMulInvariantMeasure S.Δ V SurfaceGroup.skyArea := G.loops.area_invariant
end Geodesics

/-- The surface is compact and its group is discrete. -/
structure Closed (S : SurfaceGroup) : Prop where
  discrete : S.Discrete
  compact : ∃ K : Set Sky, IsCompact K ∧ ∀ p : Sky, ∃ γ : S.Δ, γ • p ∈ K

namespace Closed
variable {S : SurfaceGroup} {l : ℕ → ℝ} (h : Closed S) (G : Loops S l)
include h

theorem hausdorff : T2Space S.Point := by
  haveI : ProperlyDiscontinuousSMul S.Δ Sky := ⟨fun {K J} hK hJ => h.discrete K J hK hJ⟩
  haveI : LocallyCompactSpace Sky := S.plane.symm.isClosedEmbedding.locallyCompactSpace
  exact t2Space_of_properlyDiscontinuousSMul_of_t2Space

theorem compactSpace : CompactSpace S.Point := by
  obtain ⟨K,hK,c⟩ := h.compact
  refine ⟨?_⟩
  have : (univ : Set S.Point) = S.cls '' K := by
    refine (eq_univ_of_forall fun x => ?_).symm
    obtain ⟨γ,m⟩ := c (S.rep x)
    exact ⟨_,m,(S.cls_eq.mpr ⟨γ,rfl⟩).symm.trans (S.cls_rep x)⟩
  rw [this]; exact hK.image S.cls_cont

include G in
theorem domain : ∃ D : Set V, MeasurableSet D ∧ ∀ x : V, ∃! γ : S.Δ, γ • x ∈ D := by
  haveI := h.discrete.plane
  exact domain_exists G.free_plane

/-- A fundamental domain. -/
def cell : Set V := (h.domain G).choose
theorem cell_measurable : MeasurableSet (h.cell G) := (h.domain G).choose_spec.1
theorem cell_unique (x : V) : ∃! γ : S.Δ, γ • x ∈ h.cell G := (h.domain G).choose_spec.2 x
theorem cell_fundamental : IsFundamentalDomain S.Δ (h.cell G) SurfaceGroup.skyArea :=
  .mk' (h.cell_measurable G).nullMeasurableSet (h.cell_unique G)

/-- Area on the surface. -/
def area : Measure S.Point := Measure.map S.project (SurfaceGroup.skyArea.restrict (h.cell G))

theorem area_local {K : Set V} (hK : IsCompact K) (inj : InjOn S.project K) :
    (h.area G).restrict (S.project '' K) = Measure.map S.project (SurfaceGroup.skyArea.restrict K) := by
  haveI := h.discrete.plane
  haveI := h.hausdorff
  haveI := group_countable S.Δ V
  haveI := G.area_invariant
  exact descended (h.cell_fundamental G) (h.cell_measurable G) S.project_cont S.project_eq G.free_plane hK inj

theorem area_law {G : Geodesics S l} (H : Homology G) :
    @Anchored.AreaLaw l H.cycles H.deck H.anchor S.borel (h.area G.loops) := by
  haveI := h.hausdorff
  have e : H.anchor.baseChart.map = S.project := G.chart_map
  refine @Anchored.AreaLaw.mk l H.cycles H.deck H.anchor S.borel (h.area G.loops) ?_ ?_ ?_
  · rw [e]; exact S.project_cont.measurable
  · intro K hK
    rw [e]; exact (hK.image S.project_cont).measurableSet
  · intro K hK inj
    rw [e] at inj ⊢
    refine (h.area_local G.loops hK inj).trans ?_
    rw [SurfaceGroup.skyArea,restrict_withDensity hK.measurableSet]

theorem area_real : (h.area G) univ = covolume S.Δ V SurfaceGroup.skyArea := by
  have _ := G
  haveI := h.discrete.plane
  haveI := group_countable S.Δ V
  haveI := G.area_invariant
  letI : MeasurableSpace S.Δ := ⊤
  haveI : MeasurableSMul S.Δ V :=
    { measurable_const_smul := fun γ => (continuous_const_smul γ).measurable,
      measurable_smul_const := fun _ => measurable_from_top }
  rw [area,Measure.map_apply S.project_cont.measurable MeasurableSet.univ,preimage_univ,
    Measure.restrict_apply_univ,(h.cell_fundamental G).covolume_eq_volume]
end Closed

#print axioms domain_exists
#print axioms descended
#print axioms Closed.area_law
end
end Klein.Fuchs
