import XShear

/-! # Recovering the strip frame from an orbit identification
Once a point of the parametrized collar and its chamber representative
are in the same deck orbit, a disk motion places a whole neighbourhood
in the chamber chart. Normalizing its first coordinate derivative gives
the axial frame. Conformality gives the transverse direction. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Gallery Finset
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

open Hurwitz DeckFrame
set_option synthInstance.maxHeartbeats 160000

theorem rectangle_ae (g : ℝ) : ∀ᵐ p ∂rectangle (collar g), p ∈ rect := by
  rw [rectangle,Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
  exact ⟨Set.Ioc_subset_Icc_self hp.1,Set.Ioc_subset_Icc_self hp.2⟩

theorem collar_density_pos (g : ℝ) {p : StripPoint} (hp : p ∈ rect) :
    0 < (collar g).density p.2 := by
  apply inv_pos.mpr
  apply Real.cos_pos_of_mem_Ioo
  exact ⟨by linarith only [hp.2.1,Real.pi_pos],
    hp.2.2.trans_lt (narrow.trans_lt (Real.arctan_lt_pi_div_two _))⟩

private theorem unit_frame (v : ℂ) {r ε : ℝ} (hr : 0 < r) (hv : ‖v‖ = r)
    (hε : ε = 1 ∨ ε = -1) :
    ∃ a : Axial, a.sign = ε ∧ v = r • ((a.c:ℂ) + a.s * Complex.I) := by
  let u := r⁻¹ • v
  have t : ‖u‖ = 1 := by
    rw [show u = r⁻¹ • v by rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      hv,inv_mul_cancel₀ hr.ne']
  refine ⟨⟨u.re,u.im,ε,by rw [← Radial.norm_identity,t,one_pow],
      by rcases hε with rfl|rfl <;> norm_num⟩,rfl,?_⟩
  change v = r • ((u.re:ℂ) + u.im * Complex.I)
  rw [Complex.re_add_im]
  exact (smul_inv_smul₀ hr.ne' v).symm

private def Aligned (q : Tube) (g : ℝ) (p : StripPoint) (z : Faces) (a : Axial) : Prop :=
  ∃ φ : StripPoint → ℂ, DifferentiableAt ℝ φ p ∧ φ p = z.2.val ∧
    (∀ᶠ t in 𝓝 p, Related gamma (q.F t) (place z.1 (φ t))) ∧
    fderiv ℝ φ p sx = ((collar g).density p.2 * factor z.2.val) •
      ((a.c:ℂ) + a.s * Complex.I) ∧
    fderiv ℝ φ p sy = a.sign • (Complex.I * fderiv ℝ φ p sx)

private theorem frame_exists (q : Tube) (g : ℝ) {p : StripPoint} (hp : p ∈ rect)
    (z : Faces) (h : Related gamma (q.F p) (place z.1 z.2.val)) : ∃ a, Aligned q g p z a := by
  obtain ⟨d,hd,r⟩ := h
  obtain ⟨c,i,_,k⟩ := prescribed _ (q.inside p) z.1 _ z.2.property d hd r
  let φ := c.T ∘ q.F
  have e : φ p = z.2.val := k _ (q.inside p) _ z.2.property.1 r
  have u := (c.smooth _ (q.inside p)).differentiableAt (by norm_num)
  have v := q.smooth.differentiable (by norm_num) p
  have m (w : StripPoint) : fderiv ℝ φ p w =
      fderiv ℝ c.T (q.F p) (fderiv ℝ q.F p w) := by
    rw [show φ = c.T ∘ q.F by rfl,fderiv_comp p u v]
    rfl
  have scale : ‖fderiv ℝ φ p sx‖ = (collar g).density p.2 * factor z.2.val := by
    apply mul_right_cancel₀ (Radial.factor_pos (q.inside p)).ne'
    change _ = (Real.cos p.2)⁻¹ * factor z.2.val * _
    rw [m,c.metric _ (q.inside p),q.metric _ hp,← e]
    change factor (φ p) * _ = _
    ring
  obtain ⟨a,t,b⟩ := unit_frame _ (mul_pos (collar_density_pos g hp)
    (Radial.factor_pos z.2.property.1)) scale c.eps
  refine ⟨a,φ,u.comp p v,e,?_,b,?_⟩
  · rw [← i]
    exact Filter.Eventually.of_forall fun w => c.relates _ (q.inside w)
  · rw [m,m,(q.cr p hp).self_of_nhds,c.conformal _ (q.inside p),t]

open scoped Classical in
private def axisAt (q : Tube) (g : ℝ) (p : StripPoint) (z : Faces) : Axial :=
  if h : ∃ a, Aligned q g p z a then h.choose else ⟨1,0,1,by norm_num,by norm_num⟩

def frame (q : Tube) (g : ℝ) (k : Strip μ (collar g))
    (h : ∀ᵐ p ∂rectangle (collar g), Related gamma (q.F p) (place (k.chart p).1 (k.chart p).2.val))
    (l : ∀ᵐ p ∂rectangle (collar g), k.chart p ∈ k.region ∧ k.coord (k.chart p) = p) :
    StripData q g where
  strip := k
  axes p := axisAt q g p (k.chart p)
  inChart := l
  change := by
    filter_upwards [rectangle_ae g,h] with p hp hr
    have e := frame_exists q g hp (k.chart p) hr
    change Aligned q g p (k.chart p) (axisAt q g p (k.chart p))
    rw [axisAt,dif_pos e]
    exact e.choose_spec

#print axioms frame

end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut

