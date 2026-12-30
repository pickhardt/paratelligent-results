import NFeet

/-! # The normal exponential map
The surface near the curves in distance and length coordinates. The area of the
part of one colour at distance at most 0.9 is the image of the density `cosh t`
on the normal rays, each stopped when its foot is no longer nearest. -/
namespace Klein.Fuchs
open MeasureTheory Set Topology Filter
open scoped Pointwise ENNReal NNReal
open Primitive Primitive.Lifted Darts.Project Pants.Weave.Paving Riemann
open Spline.Axis (time)
open Spline.Deck.Patches (weight measurable_weight Fermi.root Fermi.plane)
open Spline.Deck.Patches.Window (long rot)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

variable {S : SurfaceGroup} {l : ℕ → ℝ} (G : Geodesics S l)

/-! ### Area in normal coordinates -/

theorem tube_spot (i : ℕ) (p : V) : S.plane (tube G i p) = G.turn i 0 • spot G i (-p.1) p.2 := by
  have hF := S.F_lorentz (G.path i 0)
  let A : Lin := ((S.F (G.path i 0)).trans (G.turn i 0).val.symm).trans (G.pose i).symm
  have hA : Lorentz A := (hF.trans (S.lorentz _ (G.turn i 0).property).symm).trans (G.posed i).symm
  have back (z : Space) : S.F (G.path i 0) z = (G.turn i 0).val (G.pose i (A z)) := by
    change _ = (G.turn i 0).val (G.pose i ((G.pose i).symm ((G.turn i 0).val.symm _)))
    rw [(G.pose i).apply_symm_apply,(G.turn i 0).val.apply_symm_apply]; rfl
  have cancel (z w : Space) (h : S.F (G.path i 0) z = (G.turn i 0).val (G.pose i w)) : A z = w := by
    rw [back] at h
    exact (G.pose i).injective ((G.turn i 0).val.injective h)
  have a0 : A Lifted.base = (1,0,0) := by
    refine cancel _ _ ((G.turn_spec i 0).symm.trans ?_)
    simp [ray]
  have a1 : A (0,G.tangent i 0) = (0,1,0) := by
    refine cancel _ _ ?_
    rw [←G.arrow_level,Geodesics.arrow,(S.F _).apply_symm_apply]; simp
  set v := G.tangent i 0
  have hv : v.1*v.1+v.2*v.2 = 1 := G.tangent_unit i 0
  have a2 : A (0,(v.2,-v.1)) = (0,0,-1) := by
    have p0 := hA.inner (0,(v.2,-v.1)) Lifted.base
    have p1 := hA.inner (0,(v.2,-v.1)) (0,v)
    have p2 := hA.volume Lifted.base (0,v) (0,(v.2,-v.1))
    rw [a0] at p0 p2
    rw [a1] at p1 p2
    simp only [lor,Lifted.dot,Lifted.base,det3,Lifted.det] at p0 p1 p2
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change _ = (0:ℝ); linarith
    · change _ = (0:ℝ); linarith
    · change _ = (-1:ℝ); linarith
  have e : ((time (fermi p),rot v (fermi p)):Space) = time (fermi p) • Lifted.base+(p.1 • (0,(v.2,-v.1))+(fermi p).2 • (0,v)) := by
    have : (fermi p).1 = p.1 := rfl
    ext <;> simp [rot,Lifted.base,this] <;> ring
  have t : time (fermi p) = √(1+p.1^2)*Real.cosh p.2 := Spline.Deck.Patches.Fermi.time_eq p.1 p.2
  have w : (fermi p).2 = √(1+p.1^2)*Real.sinh p.2 := rfl
  apply Subtype.ext
  change S.F _ (time _,_) = (G.turn i 0).val (G.pose i _)
  rw [show ((time (tube G i p),tube G i p):Space) = _ from graph G.chart (motionOf (axis_lorentz G i)) (fermi p)]
  refine ((S.F _).apply_symm_apply _).trans ?_
  change S.F (G.path i 0) (time (fermi p),rot v (fermi p)) = _
  rw [back,e]
  congr 2
  rw [map_add,map_add,map_smul,map_smul,map_smul,a0,a1,a2,t,w]
  ext <;> simp

/-- The points `spot` in the coordinates of the plane. -/
def slide (i : ℕ) (p : V) : V := S.plane.symm (spot G i p.1 p.2)

theorem slide_tube (i : ℕ) (p : V) : slide G i p = (G.turn i 0)⁻¹ • tube G i (-p.1,p.2) := by
  apply S.plane.injective
  rw [S.plane_smul,tube_spot,slide,S.plane.apply_symm_apply,inv_smul_smul,neg_neg]

theorem slide_cont (i : ℕ) : Continuous (slide G i) := S.plane.symm.continuous.comp (spot_cont G i)
theorem slide_inj (i : ℕ) : Function.Injective (slide G i) := by
  rintro ⟨x,s⟩ ⟨y,t⟩ h
  obtain ⟨rfl,rfl⟩ := spot_inj G (S.plane.symm.injective h); rfl
theorem slide_project (i : ℕ) (p : V) : S.project (slide G i p) = S.cls (spot G i p.1 p.2) := by
  rw [SurfaceGroup.project,slide,S.plane.apply_symm_apply]

theorem slide_area (i : ℕ) : MeasurePreserving (slide G i) volume SurfaceGroup.skyArea := by
  have a : MeasurePreserving (fun p : V => (-p.1,p.2)) volume volume := by
    rw [Measure.volume_eq_prod ℝ ℝ]
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (.id _)
  haveI := G.area_invariant
  have b : MeasurePreserving (fun v : V => (G.turn i 0)⁻¹ • v) SurfaceGroup.skyArea SurfaceGroup.skyArea := by
    refine ⟨(continuous_const_smul _).measurable,Measure.ext fun T hT => ?_⟩
    rw [Measure.map_apply (continuous_const_smul _).measurable hT]
    exact measure_preimage_smul_of_nullMeasurableSet hT.nullMeasurableSet _
  have := b.comp ((tube_area G i).comp a)
  rwa [show slide G i = _ from funext (slide_tube G i)]

def swell (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.cosh t)
theorem swell_measurable : Measurable swell := Real.continuous_cosh.measurable.ennreal_ofReal

theorem sinh_area {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : MeasurePreserving (fun t => σ*Real.sinh t) (volume.withDensity swell) volume := by
  have m : Measurable Real.sinh := Real.continuous_sinh.measurable
  have a : MeasurePreserving Real.sinh (volume.withDensity swell) volume := by
    refine ⟨m,Measure.ext fun T hT => ?_⟩
    rw [Measure.map_apply m hT,withDensity_apply _ (m hT)]
    have im : Real.sinh '' (Real.sinh ⁻¹' T) = T := image_preimage_eq T Real.sinh_surjective
    have k := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (m hT)
      (fun t _ => (Real.hasDerivAt_sinh t).hasDerivWithinAt.hasFDerivWithinAt) Real.sinh_injective.injOn (fun _ => 1)
    simp only [ContinuousLinearMap.det_one_smulRight] at k
    rw [im] at k
    simp only [lintegral_one,Measure.restrict_apply_univ,mul_one] at k
    rw [k]
    refine lintegral_congr fun t => ?_
    rw [swell,abs_of_pos (Real.cosh_pos t)]
  rcases hσ with rfl|rfl
  · simpa using a
  · have := (Measure.measurePreserving_neg (volume : Measure ℝ)).comp a
    simpa [Function.comp_def] using this

/-- Time and foot coordinates on one side of the `i`-th geodesic. -/
def push (i : ℕ) (σ : ℝ) (p : V) : V := slide G i (σ*Real.sinh p.1,p.2)

theorem push_area (i : ℕ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    MeasurePreserving (push G i σ) ((volume : Measure V).withDensity fun p => swell p.1) SurfaceGroup.skyArea := by
  have a := (sinh_area hσ).prod (.id (volume : Measure ℝ))
  rw [prod_withDensity_left swell_measurable] at a
  rw [←Measure.volume_eq_prod] at a
  exact (slide_area G i).comp a

theorem push_cont (i : ℕ) (σ : ℝ) : Continuous (push G i σ) :=
  (slide_cont G i).comp ((continuous_const.mul (Real.continuous_sinh.comp continuous_fst)).prodMk continuous_snd)

theorem push_inj (i : ℕ) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : Function.Injective (push G i σ) := by
  rintro ⟨x,s⟩ ⟨y,t⟩ h
  have k := slide_inj G i h
  have n : σ ≠ 0 := by rcases hσ with h|h <;> simp [h]
  exact Prod.ext (Real.sinh_injective (mul_left_cancel₀ n (show σ*Real.sinh x = σ*Real.sinh y from congrArg (fun z : V => z.1) k))) (show s = t from congrArg (fun z : V => z.2) k)

/-- Area under the projection of a measurable set on which it is injective. -/
theorem area_piece (h : Closed S) {K : Set V} (hK : MeasurableSet K) (inj : InjOn S.project K) :
    MeasurableSet (S.project '' K) ∧ (h.area G.loops).restrict (S.project '' K) = Measure.map S.project (SurfaceGroup.skyArea.restrict K) := by
  haveI := h.discrete.plane
  haveI := h.hausdorff
  haveI := group_countable S.Δ V
  haveI := G.area_invariant
  haveI : SecondCountableTopology S.Point :=
    (S.project_open.isQuotientMap S.project_cont S.project_onto).secondCountableTopology S.project_open
  have mI : MeasurableSet (S.project '' K) := hK.image_of_continuousOn_injOn S.project_cont.continuousOn inj
  refine ⟨mI,?_⟩
  have hq := S.project_cont
  have hD := h.cell_fundamental G.loops
  have mD := h.cell_measurable G.loops
  ext T hT
  rw [Closed.area,Measure.restrict_apply hT,Measure.map_apply hq.measurable (hT.inter mI),Measure.map_apply hq.measurable hT,
    Measure.restrict_apply (hq.measurable (hT.inter mI)),Measure.restrict_apply (hq.measurable hT)]
  letI : MeasurableSpace S.Δ := ⊤
  haveI : MeasurableSMul S.Δ V :=
    { measurable_const_smul := fun γ => (continuous_const_smul γ).measurable
      measurable_smul_const := fun _ => measurable_from_top }
  set E := S.project ⁻¹' T ∩ K
  have mE : MeasurableSet E := (hq.measurable hT).inter hK
  have e : S.project ⁻¹' (T ∩ S.project '' K) ∩ h.cell G.loops = ⋃ γ : S.Δ, γ • E ∩ h.cell G.loops := by
    ext p
    simp only [mem_inter_iff,mem_preimage,mem_iUnion,mem_smul_set]
    constructor
    · rintro ⟨⟨a,k,hk,h⟩,d⟩
      obtain ⟨γ,g⟩ := (S.project_eq k p).mp h
      exact ⟨γ,⟨k,⟨by change S.project k ∈ T; rwa [h],hk⟩,g⟩,d⟩
    · rintro ⟨γ,⟨k,⟨a,hk⟩,g⟩,d⟩
      have h : S.project k = S.project p := (S.project_eq k p).mpr ⟨γ,g⟩
      exact ⟨⟨h ▸ a,k,hk,h⟩,d⟩
  rw [e,hD.measure_eq_tsum E,measure_iUnion]
  · intro γ δ n
    refine disjoint_left.mpr ?_
    rintro p ⟨⟨k,⟨_,hk⟩,g⟩,_⟩ ⟨⟨j,⟨_,hj⟩,h⟩,_⟩
    have g' : γ • k = p := g
    have h' : δ • j = p := h
    have a : k = j := inj hk hj (((S.project_eq k p).mpr ⟨γ,g'⟩).trans ((S.project_eq j p).mpr ⟨δ,h'⟩).symm)
    subst a
    apply n
    have : (δ⁻¹*γ) • k = k := by rw [mul_smul,g',←h',inv_smul_smul]
    exact (inv_mul_eq_one.mp (G.free_plane _ _ this)).symm
  · intro γ
    exact (mE.const_smul γ).inter mD

#print axioms push_area
#print axioms area_piece
end
end Klein.Fuchs
