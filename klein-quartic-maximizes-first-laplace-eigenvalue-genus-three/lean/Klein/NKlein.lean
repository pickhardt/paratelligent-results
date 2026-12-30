import NPath

/-! # The fields of a deformation on the Klein quartic
All geometric fields used in the comparison are constructed: the 21 coverings,
the six differentials, their transformation under the 336 symmetries and their
traces. The solutions of two elliptic equations remain, as cited data. -/
namespace Klein.Core.Cylinder
open MeasureTheory Real Set
open Klein.Stability Klein.Stability.Tiles.Triangulation Klein.Stability.Tiles.Triangulation.Standard
open Klein.Stability.Tiles.Triangulation.Standard.MirrorCut Klein.Stability.Tiles.Triangulation.Standard.Broken
open Klein.Stability.Symmetry.Canonical Klein.Stability.ComplexTest Klein.Stability.ComplexColumn Klein.Stability.Symmetry.Fano Klein.Stability.Symmetry.Projective
open scoped UpperHalfPlane MatrixGroups ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 35000
local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

section Motions
variable (u : UpperUniformization)

/-- The label of the inverse symmetry. -/
def back (k : Symmetry.G) : Symmetry.G := relative k 0

theorem moved_item (k j : Symmetry.G) : (item k).times (item j) = item ((relative k).symm j) := by
  obtain ⟨i,hi⟩ := labelled_element (times_mem _ _ (named k) (named j))
  have s := solve hi.symm
  rw [←hi]
  exact congrArg item ((Equiv.eq_symm_apply _).mpr s)

theorem motion_back (k : Symmetry.G) (p : KleinCurve) :
    motion u.data.edge k (motion u.data.edge (back k) p) = p := by
  have e : (item k).times (item (back k)) = item 0 := by rw [moved_item,back,Equiv.symm_apply_apply]
  rw [←motion_mul u.data.edge k (back k) 0 e,motion_one]

theorem back_motion (k : Symmetry.G) (p : KleinCurve) :
    motion u.data.edge (back k) (motion u.data.edge k p) = p := by
  have inj : Function.Injective (motion u.data.edge k) := by
    have a := motion_back u (back k)
    intro x y h
    have hx := a x
    have hy := a y
    have kx := motion_back u k (motion u.data.edge (back (back k)) x)
    have ky := motion_back u k (motion u.data.edge (back (back k)) y)
    rw [hx] at kx
    rw [hy] at ky
    rw [kx,ky] at h
    rw [←hx,←hy,h]
  exact inj (motion_back u k _)
end Motions

section Assembly
variable {u : UpperUniformization} {L : ℝ} {o : Box.Point} (ref : Box.Reference L o)
  {g : ℝ} (s : ScalarInputs u g)

theorem surface_compact : CompactSpace KleinCurve := Klein.Stability.Tiles.Triangulation.Projectivization.compact

/-- The squared norm of a differential is continuous on the surface. -/
theorem row_continuous (x : SixVector) : Continuous fun p => ‖evaluate (surfaceRow s ref p) x‖^2 := by
  haveI : CompactSpace KleinCurve := surface_compact
  have h := point_cont u.data.edge
  have qm := h.isClosedMap.isQuotientMap h (onto u.data.edge)
  rw [qm.continuous_iff]
  have e : (fun p => ‖evaluate (surfaceRow s ref p) x‖^2) ∘ surfacePoint u.data.edge =
      fun p => ‖(theSeed s).field (parts x) p‖^2 := funext fun p => by
    simp only [Function.comp_apply,row_field]
  rw [e]
  exact ((theSeed s).continuous_field _).norm.pow 2

theorem area_open : u.area.IsOpenPosMeasure := by
  constructor
  intro U hU ne z
  obtain ⟨p,hp⟩ := ne
  obtain ⟨w,rfl⟩ := coverMap_onto u p
  obtain ⟨V,oV,wV,sV,law⟩ := u.local_area w w.im_pos
  have c : ContinuousAt u.p w := (upper_continuous u).continuousAt
    ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds w.im_pos)
  have n : V ∩ u.p ⁻¹' U ∈ 𝓝 (w:ℂ) := Filter.inter_mem (oV.mem_nhds wV) (c.preimage_mem_nhds (hU.mem_nhds hp))
  obtain ⟨r,hr,hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp n
  have k := law (Metric.closedBall w r) (isCompact_closedBall _ _) fun x hx => (hB hx).1
  have zero : u.area (u.p '' Metric.closedBall w r) = 0 :=
    measure_mono_null (by rintro _ ⟨x,hx,rfl⟩; exact (hB hx).2) z
  rw [zero] at k
  have m : Measurable fun w : ℂ => ENNReal.ofReal (1/w.im^2) :=
    ENNReal.measurable_ofReal.comp (measurable_const.div (Complex.measurable_im.pow_const 2))
  have a := (lintegral_eq_zero_iff m).mp k.symm
  rw [Filter.EventuallyEq,ae_restrict_iff' Metric.isClosed_closedBall.measurableSet] at a
  have b : volume (Metric.closedBall (w:ℂ) r) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.mp a)
    simp only [mem_setOf_eq,Classical.not_imp]
    refine ⟨hx,?_⟩
    have p : 0 < x.im := sV (hB hx).1
    have q : 0 < 1/x.im^2 := by positivity
    simpa [ENNReal.ofReal_eq_zero] using p.ne'
  exact (Metric.measure_closedBall_pos volume (w:ℂ) hr).ne' b

theorem symmetry_data (k : Symmetry.G) : ∃ (ϖ : Equiv.Perm (Fin 21)) (σ c : Fin 21 → ℝ),
    (∀ i, σ i = 1 ∨ σ i = -1) ∧
    (∀ i r, motion u.data.edge k (curve u ref i r) = curve u ref (ϖ i) (σ i*r+c i)) ∧
    ∀ i j, Darts.cosineEntry (ϖ i) (ϖ j) = (if (item k).sign then 1 else -1)*Darts.cosineEntry i j :=
  symmetry_curves u ref k

variable (u) in
def curvePerm (k : Symmetry.G) : Equiv.Perm (Fin 21) := (symmetry_data (u := u) ref k).choose
variable (u) in
def curveSide (k : Symmetry.G) : Fin 21 → ℝ := (symmetry_data (u := u) ref k).choose_spec.choose
variable (u) in
def curveShift (k : Symmetry.G) : Fin 21 → ℝ := (symmetry_data (u := u) ref k).choose_spec.choose_spec.choose

theorem side_or (k : Symmetry.G) (i : Fin 21) : curveSide u ref k i = 1 ∨ curveSide u ref k i = -1 :=
  (symmetry_data (u := u) ref k).choose_spec.choose_spec.choose_spec.1 i
theorem curve_motion (k : Symmetry.G) (i : Fin 21) (r : ℝ) : motion u.data.edge k (curve u ref i r) =
    curve u ref (curvePerm u ref k i) (curveSide u ref k i*r+curveShift u ref k i) :=
  (symmetry_data (u := u) ref k).choose_spec.choose_spec.choose_spec.2.1 i r
theorem perm_cosine (k : Symmetry.G) (i j : Fin 21) :
    Darts.cosineEntry (curvePerm u ref k i) (curvePerm u ref k j) =
      (if (item k).sign then 1 else -1)*Darts.cosineEntry i j :=
  (symmetry_data (u := u) ref k).choose_spec.choose_spec.choose_spec.2.2 i j

/-- The coverings, indexed by numbers. -/
def lifts (u : UpperUniformization) (i : ℕ) : Lift L u.area := curveLift u ref (if h : i < 21 then ⟨i,h⟩ else 0)

theorem lifts_fin (i : Fin 21) : lifts ref u i = curveLift u ref i := by
  rw [lifts,dif_pos i.isLt]

def curveFrames (i : ℕ) : Frame (lifts ref u i) (surfaceRow s ref) :=
  coverFrame ref s (curveFrame ref (if h : i < 21 then ⟨i,h⟩ else 0)) (curve_deck ref _)

theorem frames_along (i : Fin 21) (t : ℝ) (x : SixVector) :
    (curveFrames ref s i).along t x = (coverFrame ref s (curveFrame ref i) (curve_deck ref i)).along t x := by
  have e : (if h : i.val < 21 then (⟨i.val,h⟩ : Fin 21) else 0) = i := by rw [dif_pos i.isLt]
  have a (j : Fin 21) (h : j = i) : (coverFrame ref s (curveFrame ref j) (curve_deck ref j)).along t x =
      (coverFrame ref s (curveFrame ref i) (curve_deck ref i)).along t x := by subst h; rfl
  exact a _ e

/-- The solutions of the two elliptic equations of a deformation in the
direction `seed`: the conformal factor v of the hyperbolic metric in the
deformed conformal class, and the potential Z of the 21 curves. Existence,
regularity and the weak formulations are standard elliptic theory. -/
structure Solutions (seed : SixVector) where
  v : KleinCurve → ℝ
  dv : KleinCurve → ℂ
  Z : KleinCurve → ℝ
  dZ : KleinCurve → ℂ
  continuous : Continuous v ∧ Continuous Z
  measurable : Measurable dv ∧ Measurable dZ
  bounded : ∃ C, ∀ p, ‖dv p‖ ≤ C ∧ ‖dZ p‖ ≤ C
  Test : (KleinCurve → ℝ) → (KleinCurve → ℂ) → Prop
  test_one : Test (fun _ => 1) (fun _ => 0)
  test_v : Test v dv
  test_Z : Test Z dZ
  test_below : ∀ c, Test (fun p => max (c-v p) 0) (fun p => if v p < c then -dv p else 0)
  test_above : ∀ c, Test (fun p => max (v p-c) 0) (fun p => if c < v p then dv p else 0)
  test_neg : Test (fun p => max (-Z p) 0) (fun p => if Z p < 0 then -dZ p else 0)
  curvature : ∀ f df, Test f df →
    (∫ p, pairing (evaluate (surfaceRow s ref p) seed) (dv p) (df p) ∂u.area) +
      (∫ p, reaction (‖evaluate (surfaceRow s ref p) seed‖^2) (v p) * f p ∂u.area) = 0
  potential : ∀ f df, Test f df →
    (∑ i ∈ Finset.range 21, (∫ r, f ((lifts ref u i).proj (point r 0)) ∂arc L)) =
      (∫ p, inner₀ (df p) (dZ p) ∂u.area) + 2*(∫ p, f p * Z p ∂u.area)
  right : ∀ i ∈ Finset.range 21, Slope (lifts ref u i) Z dZ 1
  left : ∀ i ∈ Finset.range 21, Slope (lifts ref u i) Z dZ (-1)
  /-- The potential of the invariant set of curves is invariant. -/
  invariant : ∀ k p, Z (motion u.data.edge k p) = Z p
  invariant_slope : ∀ k, ∀ᵐ p ∂u.area, ‖dZ (motion u.data.edge k p)‖ = ‖dZ p‖

theorem start_seed {t : ℝ} (seed : SixVector) (h : sqSize seed = t^2) : (turns seed h).col 0 = seed := by
  funext j
  change (∑ i, seed i*((six true).R (Rotation.number 0).val i j:ℂ)) = _
  have o (i : Fin 6) : (six true).R (Rotation.number 0).val i j = if i = j then 1 else 0 := by
    rw [Rotation.number_zero]; exact Rotation.model_zero i j
  simp only [o]
  rw [Finset.sum_eq_single j (fun i _ n => by simp [n]) (by simp)]
  simp

/-- The fields of a deformation, with every geometric part constructed. -/
def Solutions.fields {t : ℝ} {seed : SixVector} (d : Solutions ref s seed) (ht : 0 ≤ t) (hu : t ≤ 0.14)
    (h : sqSize seed = t^2) : FrameFields t L :=
  haveI : CompactSpace KleinCurve := surface_compact
  haveI : u.area.IsOpenPosMeasure := area_open
  haveI : IsFiniteMeasure u.area := EdgeModel.finite u.data.edge
  { Ω := KleinCurve
    point₀ := ⟨coverMap u UpperHalfPlane.I⟩
    μ := u.area
    lifts := lifts ref u
    covering := fun i _ => (upper_continuous u).comp_continuous
      (UpperHalfPlane.continuous_coe.comp (continuous_const_smul _)) fun z => UpperHalfPlane.im_pos _
    ht := ht
    hu := hu
    origin := o
    reference := ref
    seed := seed
    seed_norm := h
    row := surfaceRow s ref
    localChart := row_centered s ref
    measurable_row := fun j => (row_measurable s ref j).aestronglyMeasurable
    unitary := row_unitary s ref
    frames := fun i _ => curveFrames ref s i
    v := d.v
    dv := d.dv
    Z := d.Z
    dZ := d.dZ
    continuous := ⟨d.continuous.1,d.continuous.2,row_continuous ref s _⟩
    measurable_dv := d.measurable.1.aestronglyMeasurable
    bounded := d.bounded
    Test := d.Test
    test_one := d.test_one
    test_v := d.test_v
    test_Z := d.test_Z
    test_below := d.test_below
    test_above := d.test_above
    test_neg := d.test_neg
    curvature := by rw [start_seed]; exact d.curvature
    potential := d.potential
    measurable_dZ := d.measurable.2
    right := d.right
    left := d.left
    motion := fun k => motion u.data.edge (back k)
    motion_measure := fun k => motion_measure u.data.edge (back k)
    motion_frame := fun k p x => by
      rw [row_motion s ref k (motion u.data.edge (back k) p) x,motion_back]
    motion_Z := fun k p => d.invariant _ _
    motion_dZ := fun k => d.invariant_slope _
    perm := fun k => (curvePerm u ref k)⁻¹
    side := fun k i => curveSide u ref k ((curvePerm u ref k)⁻¹ i)
    side_unit := fun k i => side_or ref k _
    shift := fun k i => -(curveSide u ref k ((curvePerm u ref k)⁻¹ i)*curveShift u ref k ((curvePerm u ref k)⁻¹ i))
    motion_curve := fun k i r => by
      rw [lifts_fin,lifts_fin,curveLift_curve,curveLift_curve]
      set j := (curvePerm u ref k)⁻¹ i with hj
      have hi : curvePerm u ref k j = i := by simp [hj]
      have m := curve_motion (u := u) ref k j
        (curveSide u ref k j*r+ -(curveSide u ref k j*curveShift u ref k j))
      have e : curveSide u ref k j*(curveSide u ref k j*r+ -(curveSide u ref k j*curveShift u ref k j))+
          curveShift u ref k j = r := by
        rcases side_or (u := u) ref k j with e|e <;> rw [e] <;> ring
      rw [e,hi] at m
      rw [←m,back_motion]
    motion_trace := fun k i r x => by
      rw [frames_along,frames_along]
      set j := (curvePerm u ref k)⁻¹ i with hj
      have hi : curvePerm u ref k j = i := by simp [hj]
      have m := along_motion ref s k x j i (side_or (u := u) ref k j)
        (fun r => by rw [curve_motion,hi]) (curveSide u ref k j*r+ -(curveSide u ref k j*curveShift u ref k j))
      have e : curveSide u ref k j*(curveSide u ref k j*r+ -(curveSide u ref k j*curveShift u ref k j))+
          curveShift u ref k j = r := by
        rcases side_or (u := u) ref k j with e|e <;> rw [e] <;> ring
      rw [e] at m
      rw [m]
      cases (item k).sign <;> simp [direct_value] }
end Assembly
#print axioms Solutions.fields
end
end Klein.Core.Cylinder
