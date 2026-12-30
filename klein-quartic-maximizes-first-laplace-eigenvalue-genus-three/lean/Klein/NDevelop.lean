import NFrame
import NHolonomy
import FourteenDegreeCoordinates

/-! # The periods of a deformed curve from the developing map
The deformed hyperbolic metric has a developing map into the upper half-plane,
equivariant under its holonomy. The height functions, the metric identity along
the curve and the translation length used in the comparison are proved from it.
What is assumed is that the trace of the holonomy is the one of the
corresponding cuff or word on the glued surface. -/
namespace Klein.Core.Cylinder
open MeasureTheory Real Finset Set Box Box.Tetra Pants
open scoped ComplexConjugate UpperHalfPlane MatrixGroups
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 35000

/-- A developing map of the metric e^{2v}|dz + φ̄ y² dz̄|²/y² near a curve. -/
structure Developed (φ : ℂ → ℂ) (v : ℍ → ℝ) (L : ℝ) (p : ↥Klein.CuffDomain) where
  f : ℂ → ℂ
  df : ℂ → ℂ →L[ℝ] ℂ
  deriv : ∀ z : ℂ, 0 < z.im → HasFDerivAt f (df z) z
  cont : ContinuousOn df {z | 0 < z.im}
  upper : ∀ z : ℂ, 0 < z.im → 0 < (f z).im
  metric : ∀ (z : ℍ) (ξ : ℂ), ‖df z ξ‖/(f z).im =
    exp (v z)*‖ξ+conj (φ z)*(z.im:ℂ)^2*conj ξ‖/z.im
  A : SL(2,ℝ)
  move : ∀ z : ℂ, 0 < z.im →
    f ((exp L : ℂ)*z)*(A.val 1 0*f z+A.val 1 1) = A.val 0 0*f z+A.val 0 1
  hyperbolic : 2 < |A.val 0 0+A.val 1 1|
  marked : (∃ k : Fin 12, k.val < 6 ∧ |A.val 0 0+A.val 1 1| = 2*cosh (p.val k)) ∨
    ∃ i : Fin 15, |A.val 0 0+A.val 1 1| = Spin.trace (product p.val i.val (code i.val))

theorem point_axis (s : ℝ) : (point s 0 : ℂ) = Complex.I*(exp s : ℂ) := by
  rw [point_flat,show Strip.Holomorphic.height 0 = 0 by simp [Strip.Holomorphic.height]]
  simp

namespace Developed
variable {φ : ℂ → ℂ} {v : ℍ → ℝ} {L : ℝ} {p : ↥Klein.CuffDomain} (a : Developed φ v L p)

def path (s : ℝ) : ℂ := a.f (point s 0)
def velocity (s : ℝ) : ℂ := a.df (point s 0) (point s 0)

theorem path_deriv (s : ℝ) : HasDerivAt a.path (a.velocity s) s := by
  have h : HasDerivAt (fun s : ℝ => (point s 0 : ℂ)) (point s 0 : ℂ) s := by
    simp only [point_axis]
    simpa using ((Real.hasDerivAt_exp s).ofReal_comp).const_mul Complex.I
  exact (a.deriv _ (point s 0).im_pos).comp_hasDerivAt s h

theorem path_pos (s : ℝ) : 0 < (a.path s).im := a.upper _ (point s 0).im_pos

theorem velocity_continuous : Continuous a.velocity := by
  have c : Continuous (fun s : ℝ => (point s 0 : ℂ)) := UpperHalfPlane.continuous_coe.comp (point_slice 0)
  exact (a.cont.comp_continuous c fun s => (point s 0).im_pos).clm_apply c

/-- The deformed length element along the curve. -/
theorem velocity_norm (s : ℝ) : ‖a.velocity s‖/(a.path s).im =
    exp (v (point s 0))*‖1+conj ((point s 0:ℂ)^2*φ (point s 0))‖ := by
  have h := a.metric (point s 0) (point s 0)
  have n : (point s 0).im = exp s := by rw [point_im]; simp
  have e : ((point s 0 : ℂ)+conj (φ (point s 0))*((point s 0).im:ℂ)^2*conj (point s 0:ℂ)) =
      (point s 0 : ℂ)*(1+conj ((point s 0:ℂ)^2*φ (point s 0))) := by
    rw [map_mul,map_pow,n,point_axis,map_mul,Complex.conj_I,Complex.conj_ofReal]
    linear_combination (-Complex.I*conj (φ (Complex.I*(exp s:ℂ)))*(exp s:ℂ)^3)*Complex.I_sq
  have m : ‖(point s 0 : ℂ)‖ = exp s := by
    rw [point_axis,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos s)]
  change ‖a.velocity s‖/(a.path s).im = _ at h
  rw [h,e,norm_mul,m,n]
  field_simp; ring

def period {X Y u : ℝ → ℝ} (hu : ∀ s, u s = v (point s 0))
    (hX : ∀ s, X s = (conj ((point s 0:ℂ)^2*φ (point s 0))).re)
    (hY : ∀ s, Y s = (conj ((point s 0:ℂ)^2*φ (point s 0))).im) : Period L X Y u p.val := by
  have det : a.A.val 0 0*a.A.val 1 1-a.A.val 0 1*a.A.val 1 0 = 1 := by
    have h := a.A.property; rwa [Matrix.det_fin_two] at h
  let x := Classical.choice (Holonomy.axis det a.hyperbolic)
  let W (s : ℝ) := x.coord (a.path s)
  let W' (s : ℝ) : ℂ := ((x.p*x.s-x.q*x.r : ℝ):ℂ)*a.velocity s/(x.r*a.path s+x.s)^2
  have dW (s : ℝ) : HasDerivAt W (W' s) s := x.coord_deriv (a.path_deriv s) (a.path_pos s)
  have pW (s : ℝ) : 0 < (W s).im := x.coord_pos (a.path_pos s)
  have cp : Continuous a.path := continuous_iff_continuousAt.mpr fun s => (a.path_deriv s).continuousAt
  have cW : Continuous W := continuous_iff_continuousAt.mpr fun s => (dW s).continuousAt
  have cW' : Continuous W' := (continuous_const.mul a.velocity_continuous).div
    (((continuous_const.mul cp).add continuous_const).pow 2)
    fun s => pow_ne_zero 2 (x.den_ne (a.path_pos s))
  exact {
    height := fun s => (W s).im
    vert := fun s => (W' s).im/(W s).im
    hor := fun s => (W' s).re/(W s).im
    d := x.length
    positive := x.length_pos.le
    start := pW 0
    endpt := by
      have e : (point L 0 : ℂ) = (exp L : ℂ)*(point 0 0 : ℂ) := by
        rw [point_axis,point_axis]; simp; ring
      have m := a.move (point 0 0) (point 0 0).im_pos
      rw [←e] at m
      have k := x.dilate (a.path_pos 0) (a.path_pos L) m
      change (x.coord (a.path L)).im = _
      rw [k,x.exp_length,Complex.im_ofReal_mul]
    coframe := fun s _ => ⟨by
      have h := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (dW s)
      convert h using 1
      change (W s).im*((W' s).im/(W s).im) = (W' s).im
      rw [mul_div_cancel₀ _ (pW s).ne'],pW s⟩
    cont := ((Complex.continuous_im.comp cW').div (Complex.continuous_im.comp cW)
      fun s => (pW s).ne').continuousOn
    metric := fun s _ => by
      have h : ‖W' s‖/(W s).im = _ := x.speed (w := a.velocity s) (a.path_pos s)
      rw [a.velocity_norm] at h
      have e : ((W' s).re/(W s).im)^2+((W' s).im/(W s).im)^2 = (‖W' s‖/(W s).im)^2 := by
        rw [div_pow,div_pow,div_pow,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]; ring
      rw [e,h,mul_pow,hu,hX,hY,←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
      ring
    axis := by
      have c := x.cosh_length
      rcases a.marked with ⟨k,hk,t⟩|⟨i,t⟩
      · left
        refine ⟨k,hk,?_⟩
        rw [t] at c
        have q := Real.cosh_strictMonoOn.injOn (show x.length/2 ∈ Set.Ici 0 from by
          have := x.length_pos; exact div_nonneg this.le two_pos.le) (show p.val k ∈ Set.Ici 0 from (p.property k hk).le)
          (by linarith only [c])
        linarith only [q]
      · right
        exact ⟨i,by rw [←t,←c]; ring⟩ }
end Developed

/-- A deformation described by its fields, Wolpert's formula and the
developing map of the deformed metric near each of the 21 curves. -/
structure DevelopedDeformation (t L : ℝ) (p : ↥Klein.CuffDomain) where
  fields : FrameFields t L
  sign : ℝ
  orientation : sign = 1 ∨ sign = -1
  /-- Wolpert's formula for the crossings. -/
  wolpert : ∀ i ∈ range 21, ∀ j ∈ range 21,
    (∑ k, fields.gradient i k*conj (fields.gradient j k)).im =
      (sign*2*triangleAngle L)*(Darts.cosineEntry i j:ℝ)
  /-- Uniformization of the deformed metric, with its marking. -/
  developed : ∀ i (h : i ∈ range 21), Nonempty (Developed ((fields.frames i h).form fields.start).φ
    (fun z => fields.v ((fields.lifts i).proj z)) L p)

def DevelopedDeformation.toDeformation {t L : ℝ} {p : ↥Klein.CuffDomain} (d : DevelopedDeformation t L p) :
    Deformation t L p.val :=
  FrameDeformation.toDeformation {
    fields := d.fields
    sign := d.sign
    orientation := d.orientation
    wolpert := d.wolpert
    period := fun i h => (Classical.choice (d.developed i h)).period (fun _ => rfl)
      (fun s => by
        rw [HarmonicFields.X,dif_pos h,Quadratic.flatten,←point_flat]; rfl)
      (fun s => by
        rw [HarmonicFields.Y,dif_pos h,Quadratic.flatten,←point_flat]; rfl) }

#print axioms DevelopedDeformation.toDeformation
end
end Klein.Core.Cylinder
