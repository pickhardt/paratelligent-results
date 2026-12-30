import NPVariation
/-! The variation on a divergence-free infinitesimal change of coordinates
vanishes on a single eigenspace. The integration laws below hold for arbitrary
smooth scalar fields before imposing an eigenvalue equation. -/
namespace Klein.Stability.Gauge
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 26000

/-- Values, gradient and covariant Hessian in an orthonormal frame. -/
structure Jet where
  f : ℂ
  u : ℂ
  v : ℂ
  xx : ℂ
  xy : ℂ
  yy : ℂ

def Jet.star (j : Jet) : Jet :=
  ⟨conj j.f, conj j.u, conj j.v, conj j.xx, conj j.xy, conj j.yy⟩

/-- Vector field and its covariant derivative, differentiation index first. -/
structure Flow where
  x : ℝ
  y : ℝ
  xx : ℝ
  xy : ℝ
  yx : ℝ
  yy : ℝ

def strain (w : Flow) : ℂ := ⟨(w.xx-w.yy)/2, (w.xy+w.yx)/2⟩

/-- Divergence of (Wf) grad k. -/
def green (w : Flow) (f k : Jet) : ℂ :=
  (w.xx*f.u + w.xy*f.v + w.x*f.xx + w.y*f.xy)*k.u +
  (w.yx*f.u + w.yy*f.v + w.x*f.xy + w.y*f.yy)*k.v +
  (w.x*f.u + w.y*f.v)*(k.xx+k.yy)

/-- Derivative of the bilinear gradient pairing along W. -/
def driftGrad (w : Flow) (f k : Jet) : ℂ :=
  w.x*(f.xx*k.u + f.xy*k.v + f.u*k.xx + f.v*k.xy) +
  w.y*(f.xy*k.u + f.yy*k.v + f.u*k.xy + f.v*k.yy)

/-- Derivative of the product along W. -/
def driftVal (w : Flow) (f k : Jet) : ℂ :=
  w.x*(f.u*k.f + f.f*k.u) + w.y*(f.v*k.f + f.f*k.v)

theorem stress {w : Flow} {f k : Jet} {g : ℝ} (div : w.xx + w.yy = 0)
    (tf : f.xx + f.yy = -(g:ℂ)*f.f) (tk : k.xx + k.yy = -(g:ℂ)*k.f) :
    -green w f k.star - green w k.star f + driftGrad w f k.star -
      (g:ℂ)*driftVal w f k.star = ComplexTest.polar (strain w) f.u f.v k.u k.v := by
  have ts : k.star.xx + k.star.yy = -(g:ℂ)*k.star.f := by
    simp only [Jet.star, ← map_add, tk, map_mul, map_neg, Complex.conj_ofReal]
  unfold green
  rw [tf, ts]
  simp only [driftGrad, driftVal, Jet.star, ComplexTest.polar, strain,
    eq_neg_of_add_eq_zero_left div, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_ofNat]
  ring

variable {S : Type*} [MeasurableSpace S]

def Vanishes (μ : Measure S) (F : S → ℂ) : Prop :=
  Integrable F μ ∧ (∫ x, F x ∂μ) = 0

structure IBP (μ : Measure S) (smooth : (S → Jet) → Prop) (W : S → Flow) : Prop where
  div : ∀ᵐ x ∂μ, (W x).xx + (W x).yy = 0
  star : ∀ {f}, smooth f → smooth (fun x => (f x).star)
  greenLaw : ∀ {f k}, smooth f → smooth k → Vanishes μ (fun x => green (W x) (f x) (k x))
  gradLaw : ∀ {f k}, smooth f → smooth k → Vanishes μ (fun x => driftGrad (W x) (f x) (k x))
  valLaw : ∀ {f k}, smooth f → smooth k → Vanishes μ (fun x => driftVal (W x) (f x) (k x))

variable {μ : Measure S} {smooth : (S → Jet) → Prop} {W : S → Flow}

theorem IBP.invariant (h : IBP μ smooth W) {f k : S → Jet} {g : ℝ}
    (hf : smooth f) (hk : smooth k)
    (tf : ∀ᵐ x ∂μ, (f x).xx + (f x).yy = -(g:ℂ)*(f x).f)
    (tk : ∀ᵐ x ∂μ, (k x).xx + (k x).yy = -(g:ℂ)*(k x).f) :
    Integrable (fun x => ComplexTest.polar (strain (W x)) (f x).u (f x).v (k x).u (k x).v) μ ∧
    (∫ x, ComplexTest.polar (strain (W x)) (f x).u (f x).v (k x).u (k x).v ∂μ) = 0 := by
  have hs := h.star hk
  have a := h.greenLaw hf hs
  have b := h.greenLaw hs hf
  have c := h.gradLaw hf hs
  have d := h.valLaw hf hs
  have eq : (fun x => -green (W x) (f x) (k x).star - green (W x) (k x).star (f x) +
      driftGrad (W x) (f x) (k x).star - (g:ℂ)*driftVal (W x) (f x) (k x).star) =ᵐ[μ]
      (fun x => ComplexTest.polar (strain (W x)) (f x).u (f x).v (k x).u (k x).v) := by
    filter_upwards [h.div, tf, tk] with x hx fx kx using stress hx fx kx
  have ab := a.1.neg.sub b.1
  have abc := ab.add c.1
  have gd := d.1.const_mul (g:ℂ)
  refine ⟨(abc.sub gd).congr eq, ?_⟩
  erw [← integral_congr_ae eq, integral_sub abc gd, integral_add ab c.1,
    integral_sub a.1.neg b.1, integral_neg, integral_const_mul, a.2, b.2, c.2, d.2]
  ring

#print axioms IBP.invariant
end
end Klein.Stability.Gauge
