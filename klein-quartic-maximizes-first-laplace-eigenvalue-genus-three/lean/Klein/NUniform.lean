import NHaar
import NGradient

/-! # A uniformized metric surface
A metric space is uniformized by the group when it is the quotient of the
hyperbolic plane, with the hyperbolic distance locally. Then its Hausdorff measure
is a constant multiple of the area of the quotient, and Lipschitz functions are
the locally Lipschitz functions of the plane. -/
namespace Klein.Fuchs
open MeasureTheory Set Topology Filter
open scoped ENNReal NNReal
open Primitive Primitive.Lifted Darts.Project Pants.Weave.Paving
open Spline.Axis (time)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

/-- `Y` is the quotient of the hyperbolic plane by the group: near every point of
the plane the projection preserves the hyperbolic distance, whose cosine is
the Lorentz product (uniformization). -/
structure Uniform (Y : Type) [MetricSpace Y] (S : SurfaceGroup) where
  map : S.Point → Y
  bijective : Function.Bijective map
  near : ∀ p : Sky, ∃ N ∈ 𝓝 p, ∀ q ∈ N, ∀ r ∈ N, Real.cosh (dist (map (S.cls q)) (map (S.cls r))) = lor q.val r.val

namespace Uniform
variable {Y : Type} [MetricSpace Y] {S : SurfaceGroup} {l : ℕ → ℝ} (e : Uniform Y S)

/-- The covering of the surface by the plane. -/
def cover (p : V) : Y := e.map (S.project p)

theorem isometric (p : V) : ∃ N, IsOpen N ∧ p ∈ N ∧ ∀ q ∈ N, ∀ r ∈ N,
    dist (e.cover q) (e.cover r) = dist (Half.half S q) (Half.half S r) := by
  obtain ⟨N,hN,k⟩ := e.near (S.plane p)
  obtain ⟨U,hU,oU,m⟩ := mem_nhds_iff.mp (S.plane.continuous.continuousAt.preimage_mem_nhds hN)
  refine ⟨U,oU,m,fun q hq r hr => Half.dist_of_cosh ?_⟩
  rw [Half.half_cosh]; exact k _ (hU hq) _ (hU hr)

theorem cover_cont : Continuous e.cover := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  obtain ⟨N,oN,hp,k⟩ := e.isometric p
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have c : Tendsto (fun q => dist (Half.half S q) (Half.half S p)) (𝓝 p) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (Half.half S).continuous.continuousAt
  refine c.congr' ?_
  filter_upwards [oN.mem_nhds hp] with q hq using (k q hq p hp).symm

theorem map_cont : Continuous e.map := by
  have q : IsQuotientMap S.project := S.project_open.isQuotientMap S.project_cont S.project_onto
  exact q.continuous_iff.mpr e.cover_cont

def homeo (h : Closed S) : S.Point ≃ₜ Y :=
  haveI := h.compactSpace
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e.map e.bijective) e.map_cont

theorem homeo_apply (h : Closed S) (x : S.Point) : e.homeo h x = e.map x := rfl

theorem cover_open (h : Closed S) : IsOpenMap e.cover := (e.homeo h).isOpenMap.comp S.project_open

/-- A map that preserves distances on a set preserves the Hausdorff measure of its subsets. -/
theorem hausdorff_on {X Z : Type*} [MetricSpace X] [MetricSpace Z] [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] [BorelSpace Z]
    {g : X → Z} {J : Set X} (k : ∀ a ∈ J, ∀ b ∈ J, dist (g a) (g b) = dist a b) {A : Set X} (hA : A ⊆ J) :
    μH[2] (g '' A) = μH[2] A := by
  let f : J → Z := fun a => g a.val
  have hf : Isometry f := Isometry.of_dist_eq fun a b => k _ a.property _ b.property
  have hc : Isometry (Subtype.val : J → X) := isometry_subtype_coe
  have a := hf.hausdorffMeasure_image (d := 2) (.inl (by norm_num)) (Subtype.val ⁻¹' A)
  have b := hc.hausdorffMeasure_image (d := 2) (.inl (by norm_num)) (Subtype.val ⁻¹' A)
  have i : (Subtype.val : J → X) '' (Subtype.val ⁻¹' A) = A := by
    rw [Subtype.image_preimage_coe,inter_eq_right.mpr hA]
  have i' : f '' (Subtype.val ⁻¹' A) = g '' A := by
    conv_rhs => rw [←i]
    rw [image_image]
  rw [←i',a,←b,i]

variable [MeasurableSpace Y] [BorelSpace Y]

/-- Area is a multiple of Hausdorff measure. -/
theorem area_hausdorff (h : Closed S) (G : Loops S l) : ∃ c : ℝ≥0, c ≠ 0 ∧
    Measure.map e.map (h.area G) = (c:ℝ≥0∞) • (μH[2] : Measure Y) := by
  obtain ⟨c,hc,hm⟩ := Half.area_haar G
  refine ⟨c,hc,?_⟩
  choose N oN hN k using e.isometric
  have ball (p : V) : ∃ K : Set V, IsCompact K ∧ p ∈ interior K ∧ K ⊆ N p := by
    obtain ⟨K,hK,a,b⟩ := exists_compact_subset (oN p) (hN p)
    exact ⟨K,hK,a,b⟩
  choose K cK iK sK using ball
  haveI := h.compactSpace
  have cov : (univ : Set S.Point) ⊆ ⋃ p, S.project '' interior (K p) := by
    intro x _
    obtain ⟨p,rfl⟩ := S.project_onto x
    exact mem_iUnion.mpr ⟨p,p,iK p,rfl⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover _ (fun p => S.project_open _ isOpen_interior) cov
  have inj (p : V) : InjOn e.cover (K p) := by
    intro q hq r hr j
    have := k p q (sK p hq) r (sK p hr)
    rw [j,dist_self] at this
    exact (Half.half S).injective (dist_eq_zero.mp this.symm)
  refine Measure.ext_of_iUnion_eq_univ (s := fun p : t => e.cover '' K p.val) ?_ fun p => ?_
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨x,rfl⟩ := e.bijective.2 y
    obtain ⟨p,hp,q,hq,rfl⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact mem_iUnion.mpr ⟨⟨p,hp⟩,q,interior_subset hq,rfl⟩
  ext T hT
  have me := e.map_cont.measurable
  have mI : MeasurableSet (e.cover '' K p.val) := ((cK p.val).image e.cover_cont).measurableSet
  rw [Measure.restrict_apply hT,Measure.restrict_apply hT,Measure.map_apply me (hT.inter mI)]
  let A := e.cover ⁻¹' T ∩ K p.val
  have mA : MeasurableSet A := (e.cover_cont.measurable hT).inter (cK p.val).measurableSet
  have e1 : e.map ⁻¹' (T ∩ e.cover '' K p.val) = e.map ⁻¹' T ∩ S.project '' K p.val := by
    ext x
    constructor
    · rintro ⟨a,q,hq,j⟩; exact ⟨a,q,hq,e.bijective.1 j⟩
    · rintro ⟨a,q,hq,rfl⟩; exact ⟨a,q,hq,rfl⟩
  have e2 : h.area G (e.map ⁻¹' T ∩ S.project '' K p.val) = SurfaceGroup.skyArea A := by
    rw [←Measure.restrict_apply (me hT),h.area_local G (cK p.val) (fun q hq r hr j => inj p.val hq hr (congrArg e.map j)),
      Measure.map_apply S.project_cont.measurable (me hT),Measure.restrict_apply (S.project_cont.measurable (me hT))]
    rfl
  have e3 : T ∩ e.cover '' K p.val = e.cover '' A := by
    ext y
    constructor
    · rintro ⟨a,q,hq,rfl⟩; exact ⟨q,⟨a,hq⟩,rfl⟩
    · rintro ⟨q,⟨a,hq⟩,rfl⟩; exact ⟨a,q,hq,rfl⟩
  have mH : MeasurableSet (Half.half S '' A) := (Half.half S).toMeasurableEquiv.measurableSet_image.mpr mA
  have e4 : SurfaceGroup.skyArea A = (c:ℝ≥0∞) * μH[2] (Half.half S '' A) := by
    have := congrArg (fun m : Measure UpperHalfPlane => m (Half.half S '' A)) hm
    simp only [Measure.smul_apply,smul_eq_mul] at this
    rwa [Measure.map_apply (Half.half S).continuous.measurable mH,(Half.half S).injective.preimage_image] at this
  have e5 : μH[2] (e.cover '' A) = μH[2] (Half.half S '' A) := by
    have := hausdorff_on (g := e.cover ∘ (Half.half S).symm) (J := Half.half S '' K p.val) (A := Half.half S '' A) (by
      rintro _ ⟨q,hq,rfl⟩ _ ⟨r,hr,rfl⟩
      simp only [Function.comp_apply,Homeomorph.symm_apply_apply]
      exact k p.val q (sK _ hq) r (sK _ hr)) (image_mono inter_subset_right)
    rw [←this,←image_comp]
    congr 1
    funext q; simp
  rw [e1,e2,e3,e4,Measure.smul_apply,smul_eq_mul,e5]

/-! ### Lipschitz functions -/

theorem lor_diff (p q : V) : lor (S.plane p).val (S.plane q).val = time p*time q-Lifted.dot p q :=
  (S.F_lorentz (Homology.origin S)).inner (time p,p) (time q,q)

theorem time_ge (p : V) : 1 ≤ time p := by unfold time; exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg p.1,sq_nonneg p.2])

theorem half_lipschitz : LipschitzWith 2 (Half.half S) := by
  refine LipschitzWith.of_dist_le_mul fun p q => ?_
  have c : Real.cosh (dist (Half.half S p) (Half.half S q)) = time p*time q-Lifted.dot p q := by
    rw [Half.half_cosh,lor_diff]
  generalize dist (Half.half S p) (Half.half S q) = d at c ⊢
  have s : d^2/2 ≤ Real.cosh d-1 := by
    have := Real.cosh_two_mul (d/2)
    rw [mul_div_cancel₀ d two_ne_zero,Real.cosh_sq] at this
    have a : (d/2)^2 ≤ Real.sinh (d/2)^2 := by
      rw [←sq_abs,←sq_abs (Real.sinh _),Real.abs_sinh]
      exact pow_le_pow_left₀ (abs_nonneg _) (Real.self_le_sinh_iff.mpr (abs_nonneg _)) 2
    linarith
  have a := time_square p
  have b := time_square q
  have m1 : |p.1-q.1| ≤ dist p q := le_max_left _ _
  have m2 : |p.2-q.2| ≤ dist p q := le_max_right _ _
  have n1 := sq_le_sq' (by linarith [neg_abs_le (p.1-q.1),abs_nonneg (p.1-q.1)]) ((le_abs_self _).trans m1)
  have n2 := sq_le_sq' (by linarith [neg_abs_le (p.2-q.2),abs_nonneg (p.2-q.2)]) ((le_abs_self _).trans m2)
  rw [NNReal.coe_ofNat]
  refine le_of_sq_le_sq ?_ (by positivity) |> fun z => z
  simp only [Lifted.dot] at c
  nlinarith [sq_nonneg (time p-time q)]

#print axioms area_hausdorff
end Uniform
end
end Klein.Fuchs
