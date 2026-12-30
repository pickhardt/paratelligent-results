import NForms

/-! # The frame on the surface
The six differentials as functions on the quartic: measurable, orthonormal,
bounded through embedded disks, and transforming by the explicit matrices. -/
namespace Klein.Core.Cylinder
open MeasureTheory Real Set
open Klein.Stability Klein.Stability.Tiles.Triangulation Klein.Stability.Tiles.Triangulation.Standard
open Klein.Stability.Tiles.Triangulation.Standard.MirrorCut Klein.Stability.Tiles.Triangulation.Standard.Broken
open Klein.Stability.Symmetry.Canonical Klein.Stability.ComplexTest Klein.Stability.ComplexColumn Klein.Stability.Symmetry.Fano
open scoped UpperHalfPlane MatrixGroups ComplexConjugate Topology RealInnerProductSpace InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 35000
local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

variable {u : UpperUniformization} {g : ℝ} (s : ScalarInputs u g)

/-- The coefficients of the j-th differential in the six products of the canonical forms. -/
def coef (j : Fin 6) : Fin 6 → ℂ := coordinates s (Pi.single j 1,0)

/-- The coefficients of a combination. -/
def mixed (x : SixVector) : Fin 6 → ℂ := fun i => ∑ j, x j*coef s j i

abbrev theSeed := (generator s).seed

/-- The real coordinates of a tangent vector used on the chambers. -/
def parts (x : SixVector) : Parts := (fun j => (x j).re,fun j => -(x j).im)

theorem seed_plus (j : Fin 6) (x : Faces) : (theSeed s).field (Pi.single j 1,0) x = (theSeed s).plus j x := by
  rw [Seed.field,synth,synth]
  simp [Finset.sum_eq_single j,Pi.single_apply]

theorem seed_minus (j : Fin 6) (x : Faces) :
    (theSeed s).minus j x = (if (item x.1).sign then Complex.I else -Complex.I)*(theSeed s).plus j x :=
  Klein.Stability.Tiles.Triangulation.partner _ (theSeed s).basis j x

theorem mixed_field (x : SixVector) (p : Faces) :
    bel (item p.1).sign ((theSeed s).field (parts x) p) = ∑ j, x j*bel (item p.1).sign ((theSeed s).plus j p) := by
  rw [Seed.field,synth,synth,←Finset.sum_add_distrib]
  have e (j : Fin 6) : (parts x).1 j • (theSeed s).plus j p+(parts x).2 j • (theSeed s).minus j p =
      (if (item p.1).sign then conj (x j) else x j)*(theSeed s).plus j p := by
    rw [seed_minus]
    change (x j).re • _+(-(x j).im) • _ = _
    split
    · apply Complex.ext <;> (simp; try ring)
    · apply Complex.ext <;> (simp; try ring)
  rw [Finset.sum_congr rfl fun j _ => e j]
  cases (item p.1).sign
  · simp [bel,direct_value]
  · simp [bel,direct_value]

/-- The derivative of the chamber frame at its centre. -/
def speed (p : Faces) : ℂ := _root_.deriv ((s.analysis.realized u).tiling.chambers.layout.frame p).atZ 0

/-- The chamber field at a chamber point is the differential in the chamber frame. -/
theorem mixed_disk (x : SixVector) (p : Faces) : bel (item p.1).sign ((theSeed s).field (parts x) p) =
    speed s p^2*quadratic u (mixed s x) (DeckFrame.place p.1 p.2.val) := by
  have f (j : Fin 6) : bel (item p.1).sign ((theSeed s).plus j p) =
      speed s p^2*quadratic u (coef s j) (DeckFrame.place p.1 p.2.val) := by
    rw [←seed_plus,seed_formula]
    cases (item p.1).sign <;> simp [bel,direct_value,coef,speed]
  rw [mixed_field]
  simp only [f]
  simp only [quadratic,mixed,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The norm of the differentials on the chambers and in the half-plane. -/
theorem size_field (x : SixVector) (p : Faces) {z : ℍ} (e : coverMap u z = surfacePoint u.data.edge p) :
    size u (mixed s x) z = ‖(theSeed s).field (parts x) p‖ := by
  have hp := pos_in p
  have h0 : coverMap u z = coverMap u (lifted hp) := e.trans (u.data.disk.reads _ hp)
  rw [size_deck u _ h0,size_disk]
  have c : cay (lifted hp : ℂ) = DeckFrame.place p.1 p.2.val := cay_upper hp
  rw [c]
  have n := congrArg norm (mixed_disk s x p)
  have b (t : Bool) (v : ℂ) : ‖bel t v‖ = ‖v‖ := by cases t <;> simp [bel,direct_value]
  rw [b,speed] at n
  rw [n,←b (item p.1).sign (_^2*_),field_size,frame_at]

theorem compactInt {f : Faces → ℝ} (c : Continuous f) : Integrable f μ :=
  c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section Row
variable {L : ℝ} {o : Box.Point} (ref : Box.Reference L o)

/-- A point over each point of the surface. -/
def over (u : UpperUniformization) (p : KleinCurve) : ℍ := (lift_section u ref).choose p
theorem over_measurable : Measurable fun p => (over ref u p : ℂ) := (lift_section u ref).choose_spec.1
theorem over_cover (p : KleinCurve) : coverMap u (over ref u p) = p := (lift_section u ref).choose_spec.2 p

/-- The frame of the six differentials as functions on the surface. -/
def surfaceRow (p : KleinCurve) : SixVector := fun j => form u (coef s j) (over ref u p)*((over ref u p).im:ℂ)^2

theorem row_measurable (j : Fin 6) : Measurable fun p => surfaceRow s ref p j := by
  have h : ContinuousOn (form u (coef s j)) {w | 0 < w.im} := (form_hol u _).continuousOn
  have m : Measurable (({w : ℂ | 0 < w.im}).restrict (form u (coef s j))) := h.restrict.measurable
  have o : Measurable fun p => (⟨(over ref u p : ℂ),(over ref u p).im_pos⟩ : {w : ℂ | 0 < w.im}) :=
    (over_measurable (u := u) ref).subtype_mk
  exact (m.comp o).mul ((Complex.measurable_ofReal.comp (Complex.measurable_im.comp (over_measurable (u := u) ref))).pow_const 2)

theorem row_size (p : KleinCurve) (x : SixVector) :
    ‖evaluate (surfaceRow s ref p) x‖ = size u (mixed s x) (over ref u p) := by
  have e : evaluate (surfaceRow s ref p) x = form u (mixed s x) (over ref u p)*((over ref u p).im:ℂ)^2 := by
    change _ = form u (fun i => ∑ j, x j*coef s j i) _*_
    rw [←form_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [surfaceRow]; ring
  rw [e,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]; rfl

theorem row_cover (z : ℍ) (x : SixVector) :
    ‖evaluate (surfaceRow s ref (coverMap u z)) x‖ = size u (mixed s x) z := by
  rw [row_size]; exact size_deck u _ (over_cover ref _)

theorem row_field (p : Faces) (x : SixVector) :
    ‖evaluate (surfaceRow s ref (surfacePoint u.data.edge p)) x‖ = ‖(theSeed s).field (parts x) p‖ := by
  rw [row_size]; exact size_field s x p (over_cover ref _)

theorem field_mass (y : Parts) : (∫ p, ‖(theSeed s).field y p‖^2 ∂μ) = ∑ j, (y.1 j^2+y.2 j^2) := by
  let d := theSeed s
  have e : (∫ p, ‖d.field y p‖^2 ∂μ) = productL μ (d.field y) (d.field y) := by
    simp only [productL,real_inner_self_eq_norm_sq]
  have ip : Integrable (fun p => ⟪synth d.plus y.1 p,d.field y p⟫_ℝ) μ :=
    compactInt ((synth_cont d.cp _).inner (d.continuous_field y))
  have im : Integrable (fun p => ⟪synth d.minus y.2 p,d.field y p⟫_ℝ) μ :=
    compactInt ((synth_cont d.cm _).inner (d.continuous_field y))
  have sym (f h : Faces → ℂ) : productL μ f h = productL μ h f := by
    simp only [productL,real_inner_comm]
  have ap (i : SixIndex) : productL μ (d.plus i) (d.field y) = y.1 i := by
    have a : productL μ (d.field y) (d.plus i) = productL μ (synth d.plus y.1) (d.plus i)+productL μ (synth d.minus y.2) (d.plus i) := by
      simp only [productL,Seed.field,inner_add_left]
      exact integral_add (compactInt ((synth_cont d.cp _).inner (d.cp i))) (compactInt ((synth_cont d.cm _).inner (d.cp i)))
    rw [sym,a,productL.expand d.cp (d.cp i),productL.expand d.cm (d.cp i)]
    simp [d.pp,sym (d.minus _) (d.plus _),d.pm]
  have am (i : SixIndex) : productL μ (d.minus i) (d.field y) = y.2 i := by
    have a : productL μ (d.field y) (d.minus i) = productL μ (synth d.plus y.1) (d.minus i)+productL μ (synth d.minus y.2) (d.minus i) := by
      simp only [productL,Seed.field,inner_add_left]
      exact integral_add (compactInt ((synth_cont d.cp _).inner (d.cm i))) (compactInt ((synth_cont d.cm _).inner (d.cm i)))
    rw [sym,a,productL.expand d.cp (d.cm i),productL.expand d.cm (d.cm i)]
    simp [d.mm,d.pm]
  have a : productL μ (d.field y) (d.field y) = productL μ (synth d.plus y.1) (d.field y)+productL μ (synth d.minus y.2) (d.field y) := by
    rw [productL,productL,productL,←integral_add ip im]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    change ⟪synth d.plus y.1 p+synth d.minus y.2 p,_⟫_ℝ = _
    rw [inner_add_left]
  change (∫ p, ‖d.field y p‖^2 ∂μ) = _
  rw [e,a,productL.expand d.cp (d.continuous_field y),productL.expand d.cm (d.continuous_field y),←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [ap,am]; ring

/-- The frame is orthonormal for the Petersson product. -/
theorem row_unitary (x : SixVector) : (∫ p, ‖evaluate (surfaceRow s ref p) x‖^2 ∂u.area) = sqSize x := by
  have h := surface_preserving u.data.edge
  have m : Measurable fun p => ‖evaluate (surfaceRow s ref p) x‖^2 := by
    have : Measurable fun p => evaluate (surfaceRow s ref p) x :=
      Finset.measurable_sum _ fun j _ => (row_measurable s ref j).mul_const _
    exact this.norm.pow_const 2
  change (∫ p, ‖evaluate (surfaceRow s ref p) x‖^2 ∂u.data.edge.area) = _
  rw [←h.map_eq,integral_map h.measurable.aemeasurable m.aestronglyMeasurable]
  simp only [row_field]
  rw [field_mass,sqSize]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [parts]; ring

/-- The holomorphic function representing a combination in the disk about a chamber point. -/
def fieldDisk (y : Parts) : Differential (theSeed s).disks.toDiskAtlas ((theSeed s).field y) := by
  let d := theSeed s
  have e (x : Faces) (z : ℂ) (hz : ‖z‖ < 1) : d.disks.read x z (d.field y (d.disks.pt x z)) =
      d.disks.factor x z*(d.gp.poly y.1 x z+d.gm.poly y.2 x z) := by
    rw [Seed.field,Trivialization.read_add,d.gp.expand _ _ _ hz,d.gm.expand _ _ _ hz]; ring
  exact {
    q := fun x z => d.gp.poly y.1 x z+d.gm.poly y.2 x z
    holomorphic := fun x => (d.gp.analytic _ x).add (d.gm.analytic _ x)
    origin := fun x => by
      have k := e x 0 (by norm_num)
      simpa [Trivialization.read,Trivialization.factor,d.disks.center,d.disks.identity] using k.symm
    pullback := fun x z hz => by
      have k := congrArg norm (e x z hz)
      simpa only [Trivialization.factor,Trivialization.read_norm,norm_mul,d.disks.unit x z hz,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (1-‖z‖^2)),one_mul] using k }

theorem parts_mass (x : SixVector) : ∑ j, ((parts x).1 j^2+(parts x).2 j^2) = sqSize x := by
  rw [sqSize]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [parts]; ring

/-- The disk bound at every point. -/
def row_centered (p : KleinCurve) (x : SixVector) :
    Stability.Centered (evaluate (surfaceRow s ref p) x) (√(sqSize x)) := by
  let q := Function.surjInv (onto u.data.edge) p
  have hq : surfacePoint u.data.edge q = p := Function.surjInv_eq _ _
  have n : 0 ≤ sqSize x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have c := (fieldDisk s (parts x)).centered ((theSeed s).continuous_field _)
    (t := √(sqSize x)) (by rw [field_mass,parts_mass,sq_sqrt n]) q
  exact { q := c.q, analytic := c.analytic, integrable := c.integrable, embedded := c.embedded
          value := by rw [c.value,←row_field s ref q x,hq] }

/-- The transformation of the frame under a symmetry. -/
theorem row_motion (k : Symmetry.G) (p : KleinCurve) (x : SixVector) :
    ‖evaluate (surfaceRow s ref p) x‖ = ‖evaluate (surfaceRow s ref (motion u.data.edge k p)) (pull k x)‖ := by
  obtain ⟨q,rfl⟩ := onto u.data.edge p
  rw [motion_surface,row_field,row_field]
  congr 1
  let d := theSeed s
  have f (v : SixIndex → Faces → ℂ) (R : SixIndex → SixIndex → ℝ) (a : SixIndex → ℝ)
      (h : ∀ i, synth v (R i) (moveFace k q) = v i q) :
      synth v a q = synth v (fun j => ∑ i, a i*R i j) (moveFace k q) := by
    simp only [synth] at h ⊢
    simp only [←h,Finset.smul_sum,Finset.sum_smul,smul_smul]
    exact Finset.sum_comm
  have mv : moveFace k q = s.analysis.tiling.move slides k q := by
    rfl
  have a := f d.plus ((six true).R k) (parts x).1 fun i => by
    rw [mv]; exact Klein.Stability.Tiles.Triangulation.descent _ (six true) d.basis k i q
  have b := f d.minus ((six false).R k) (parts x).2 fun i => by
    rw [mv]; exact Klein.Stability.Tiles.Triangulation.descent _ (six false) (turnSeed d.basis) k i q
  change synth d.plus _ q+synth d.minus _ q = synth d.plus _ _+synth d.minus _ _
  rw [a,b]
  congr 2
  funext j
  simp [parts,pull]
end Row
#print axioms size_field
#print axioms row_unitary
#print axioms row_centered
#print axioms row_motion
end
end Klein.Core.Cylinder
