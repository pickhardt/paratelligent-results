import NEnergy

/-! # Coordinates along a closed geodesic
The plane in distance and length coordinates of one lifted geodesic: the
coordinates carry Lebesgue measure to hyperbolic area, and the gradient of a
function of the distance alone is dual to the normal derivative. -/
namespace Klein.Fuchs
open MeasureTheory Set Topology Filter
open scoped Pointwise ENNReal NNReal
open Primitive Primitive.Lifted Darts.Project Pants.Weave.Paving Riemann
open Spline.Axis (time)
open Spline.Deck.Patches (weight measurable_weight Fermi.root Fermi.plane)
open Spline.Deck.Patches.Window (long rot rotate dot_rot chart)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

theorem root_pos (x : ℝ) : 0 < Fermi.root x := Spline.Deck.Patches.Fermi.pos x
theorem root_sq (x : ℝ) : Fermi.root x^2 = 1+x^2 := Real.sq_sqrt (by positivity)
theorem root_cont : Continuous Fermi.root := by unfold Fermi.root; fun_prop

theorem root_deriv (x : ℝ) : HasDerivAt Fermi.root (x/Fermi.root x) x := by
  have h := (((hasDerivAt_id x).pow 2).const_add 1).sqrt (by simp only [id]; positivity)
  convert h using 1
  simp only [id,Fermi.root]
  field_simp
  ring

/-- Distance and length coordinates of the standard axis. -/
def fermi : V ≃ₜ V where
  toFun p := Fermi.plane p.1 p.2
  invFun p := (p.1,long p)
  left_inv p := by
    refine Prod.ext rfl ?_
    change Real.arsinh (Fermi.root p.1*Real.sinh p.2/Fermi.root p.1) = p.2
    rw [mul_div_cancel_left₀ _ (root_pos _).ne',Real.arsinh_sinh]
  right_inv := Spline.Deck.Patches.Window.inverse
  continuous_toFun := by
    have := root_cont
    unfold Fermi.plane; fun_prop
  continuous_invFun := by
    refine continuous_fst.prodMk (Real.continuous_arsinh.comp ?_)
    exact continuous_snd.div (root_cont.comp continuous_fst) fun p => (root_pos _).ne'

def fermiDeriv (p : V) : V →L[ℝ] V := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
  ((p.1/Fermi.root p.1*Real.sinh p.2) • ContinuousLinearMap.fst ℝ ℝ ℝ+(Fermi.root p.1*Real.cosh p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem fermi_deriv (p : V) : HasFDerivAt fermi (fermiDeriv p) p := by
  have a : HasFDerivAt (fun q : V => Fermi.root q.1) ((p.1/Fermi.root p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (root_deriv p.1).comp_hasFDerivAt p hasFDerivAt_fst
  have b : HasFDerivAt (fun q : V => Real.sinh q.2) (Real.cosh p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_sinh p.2).comp_hasFDerivAt p hasFDerivAt_snd
  convert hasFDerivAt_fst.prodMk (a.mul b) using 1
  ext <;> (simp [fermiDeriv]; try ring)

theorem fermi_det (p : V) : (fermiDeriv p).det = Fermi.root p.1*Real.cosh p.2 := by
  rw [Spline.Deck.Patches.det_apply]; simp [fermiDeriv]

theorem fermi_area : MeasurePreserving fermi volume SurfaceGroup.skyArea := by
  letI : Measure.IsAddHaarMeasure (volume : Measure V) := by
    rw [Measure.volume_eq_prod ℝ ℝ]; infer_instance
  refine ⟨fermi.continuous.measurable,?_⟩
  ext T hT
  have mE := fermi.continuous.measurable hT
  have im : fermi '' (fermi ⁻¹' T) = T := image_preimage_eq T fermi.surjective
  rw [Measure.map_apply fermi.continuous.measurable hT,SurfaceGroup.skyArea,withDensity_apply _ hT]
  conv_rhs => rw [←im]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume mE
    (fun p _ => (fermi_deriv p).hasFDerivWithinAt) fermi.injective.injOn]
  have e (p : V) : ENNReal.ofReal |(fermiDeriv p).det| * weight (fermi p) = 1 := by
    have h : 0 < Fermi.root p.1*Real.cosh p.2 := mul_pos (root_pos _) (Real.cosh_pos _)
    have t : time (fermi p) = Fermi.root p.1*Real.cosh p.2 := Spline.Deck.Patches.Fermi.time_eq _ _
    rw [fermi_det,abs_of_pos h,weight,Spline.Deck.density_eq,t,←ENNReal.ofReal_mul h.le,mul_one_div_cancel h.ne',ENNReal.ofReal_one]
  simp only [e]
  simp

/-- The metric product with a function of the distance only. -/
theorem fermi_cometric (p : V) (L : Covector) (k : ℝ) :
    cometric (fermi p) L (k • ContinuousLinearMap.fst ℝ ℝ ℝ) = (1+p.1^2)*k*(L.comp (fermiDeriv p)) (1,0) := by
  have h := (root_pos p.1).ne'
  have r := root_sq p.1
  have e : (L.comp (fermiDeriv p)) (1,0) = L (1,0)+(p.1/Fermi.root p.1*Real.sinh p.2)*L (0,1) := by
    rw [ContinuousLinearMap.comp_apply,covector_apply L (fermiDeriv p (1,0))]
    simp [fermiDeriv]
  rw [e]
  change L (1,0)*_+L (0,1)*_+(p.1*L (1,0)+(Fermi.root p.1*Real.sinh p.2)*L (0,1))*(p.1*_+(Fermi.root p.1*Real.sinh p.2)*_) = _
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.coe_fst',smul_eq_mul,mul_one,mul_zero,add_zero]
  rw [←r]
  field_simp
  linear_combination (-(k*L (1,0)*Fermi.root p.1))*r

variable {S : SurfaceGroup} {l : ℕ → ℝ} (G : Geodesics S l)

/-- A Lorentz transformation as a homeomorphism of the plane. -/
def tilt {L : Lin} (h : Lorentz L) : V ≃ₜ V where
  toFun := Riemann.shift G.chart (motionOf h)
  invFun := Riemann.shift G.chart (motionOf h.symm)
  left_inv p := by
    have e : G.chart.lift (Riemann.shift G.chart (motionOf h) p) = L (G.chart.lift p) := graph G.chart (motionOf h) p
    change (L.symm (G.chart.lift _)).2 = p
    rw [e,L.symm_apply_apply]; rfl
  right_inv p := by
    have e : G.chart.lift (Riemann.shift G.chart (motionOf h.symm) p) = L.symm (G.chart.lift p) := graph G.chart (motionOf h.symm) p
    change (L (G.chart.lift _)).2 = p
    rw [e,L.apply_symm_apply]; rfl
  continuous_toFun := cont _ _
  continuous_invFun := cont _ _

theorem tilt_area {L : Lin} (h : Lorentz L) : MeasurePreserving (tilt G h) SurfaceGroup.skyArea SurfaceGroup.skyArea :=
  ⟨(tilt G h).continuous.measurable,Measure.ext fun _ hT => (Measure.map_apply (tilt G h).continuous.measurable hT).trans
    (G.shift_area (motionOf h) (tilt G h).surjective hT)⟩

def spinLin {v : V} (h : Lifted.unit v) : Lin := (ContinuousLinearEquiv.refl ℝ ℝ).prod (rotate v h)

theorem spin_lorentz {v : V} (h : Lifted.unit v) : Lorentz (spinLin h) where
  time p := by
    change lor (p.1,rot v p.2) (p.1,rot v p.2) = 1 ∧ _ ↔ _
    simp only [lor,dot_rot h]; rfl
  inner p q := by
    change lor (p.1,rot v p.2) (q.1,rot v q.2) = _
    simp only [lor,dot_rot h]
  volume p q r := by
    have d (a b : V) : Lifted.det (rot v a) (rot v b) = Lifted.det a b := by
      unfold Lifted.unit Lifted.dot at h
      simp only [Lifted.det,rot]; linear_combination (a.1*b.2-a.2*b.1)*h
    change det3 (p.1,rot v p.2) (q.1,rot v q.2) (r.1,rot v r.2) = _
    simp only [det3,d]

/-- The motion carrying the standard axis to the `i`-th geodesic. -/
theorem axis_lorentz (i : ℕ) : Lorentz (((spinLin (G.tangent_unit i 0)).trans (S.F (G.path i 0))).trans (S.F (Homology.origin S)).symm) :=
  ((spin_lorentz _).trans (S.F_lorentz _)).trans (S.F_lorentz _).symm

/-- Distance and length coordinates of the `i`-th geodesic. -/
def tube (i : ℕ) : V ≃ₜ V := fermi.trans (tilt G (axis_lorentz G i))

theorem tube_area (i : ℕ) : MeasurePreserving (tube G i) volume SurfaceGroup.skyArea :=
  (tilt_area G _).comp fermi_area

theorem tube_project (i : ℕ) (p : V) : S.project (tube G i p) = (chart G.family i 0).map (Fermi.plane p.1 p.2) := by
  let q := Fermi.plane p.1 p.2
  have hq : upper ((time q,rot (G.tangent i 0) q):Space) := by
    have := SurfaceGroup.time_upper q
    exact ((spin_lorentz (G.tangent_unit i 0)).time (time q,q)).mpr this
  refine Eq.trans ?_ (G.proj_eq (G.path i 0) hq).symm
  apply congrArg S.cls
  apply Subtype.ext
  change S.F _ (time _,_) = S.F _ _
  rw [show ((time (tube G i p),tube G i p):Space) = _ from graph G.chart (motionOf (axis_lorentz G i)) q]
  exact (S.F _).apply_symm_apply _

theorem tube_deriv (i : ℕ) (p : V) : HasFDerivAt (tube G i)
    ((differential G.chart (motionOf (axis_lorentz G i)) (fermi p)).comp (fermiDeriv p)) p :=
  (deriv_shift G.chart (motionOf (axis_lorentz G i)) (fermi p)).comp p (fermi_deriv p)

/-- For a function of the distance, only the normal derivative contributes. -/
theorem tube_cometric (i : ℕ) (p : V) {u g : V → ℝ} (hu : DifferentiableAt ℝ u (tube G i p))
    (hg : DifferentiableAt ℝ g (tube G i p)) {k : ℝ}
    (hk : HasFDerivAt (g ∘ tube G i) (k • ContinuousLinearMap.fst ℝ ℝ ℝ) p) :
    cometric (tube G i p) (fderiv ℝ u (tube G i p)) (fderiv ℝ g (tube G i p)) =
      (1+p.1^2)*k*fderiv ℝ (u ∘ tube G i) p (1,0) := by
  let F := motionOf (axis_lorentz G i)
  let D := differential G.chart F (fermi p)
  have e : ((fderiv ℝ g (tube G i p)).comp D) = k • ContinuousLinearMap.fst ℝ ℝ ℝ := by
    have a := (hg.hasFDerivAt.comp p (tube_deriv G i p)).unique hk
    have h := (mul_pos (root_pos p.1) (Real.cosh_pos p.2)).ne'
    apply ContinuousLinearMap.ext
    intro w
    let z : V := (w.1,(w.2-p.1/Fermi.root p.1*Real.sinh p.2*w.1)/(Fermi.root p.1*Real.cosh p.2))
    have hz : fermiDeriv p z = w := by
      refine Prod.ext (by simp [fermiDeriv,z]) ?_
      simp only [fermiDeriv,z,ContinuousLinearMap.prod_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.coe_fst',ContinuousLinearMap.coe_snd',smul_eq_mul]
      rw [mul_div_cancel₀ _ h]; ring
    have b := DFunLike.congr_fun a z
    simp only [ContinuousLinearMap.comp_apply,hz] at b
    exact b
  rw [(hu.hasFDerivAt.comp p (tube_deriv G i p)).fderiv]
  change cometric (Riemann.shift G.chart F (fermi p)) _ _ = _
  rw [←G.cometric_move F (fermi p),e,fermi_cometric]; rfl

#print axioms tube_area
#print axioms tube_project
#print axioms tube_cometric
end
end Klein.Fuchs
