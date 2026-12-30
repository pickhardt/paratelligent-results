import WPair
import WPoint
import WOut

/-! # From the triangle divergence theorem to the three scalar laws

The outward contributions from the two banks add. Green's identity
uses a signed normal on the second bank. The two radial identities
use squared values and have the same sign on both sides. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 37000

variable {f u : RealField} {z w : Raw}

private theorem value_ae (h : HasJet f z) :
    ∀ᵐ p ∂μ, valL z p = f p.1 p.2.val := h.value

private theorem first_ae (h : HasJet f z) (i : Bool) :
    ∀ᵐ p ∂μ, grad i z p = rgradient (f p.1) p.2.val i := h.first i

private theorem second_ae (h : HasJet f z) (i j : Bool) :
    ∀ᵐ p ∂μ, hes i j z p = rhessianAt (f p.1) p.2.val i j := h.second i j

theorem Gauss.green (a : Gauss) (hf : ∀ i, ContDiff ℝ 2 (f i))
    (hu : ∀ i, ContDiff ℝ 2 (u i)) (h : HasJet f z) (k : HasJet u w) :
    Green z w := by
  have e := a.evaluate (fun i => greenField (f i) (u i))
    (fun i => green_diff (hf i) (hu i)) (greenIntegral z w)
    (minus (pair (bank false true z) (bank false false w))
      (pair (bank true true z) (bank true false w)))
  have g := e (by
    filter_upwards [value_ae k,first_ae h false, first_ae h true, first_ae k false, first_ae k true,
      second_ae h false false,second_ae h true true] with p v x y r t l q
    rw [green_div (hf p.1) (hu p.1) p,v,x,y,r,t,l,q]
    ring) (green_flow hf hu h k)
  unfold Green
  linarith only [g]

theorem Gauss.field (a : Gauss) (hf : ∀ i, ContDiff ℝ 2 (f i)) (h : HasJet f z) :
    FieldFlux z := by
  unfold FieldFlux
  symm
  refine a.evaluate (fun i => radialField (fun x => (f i x)^2))
    (fun i => field_diff (hf i)) (fieldIntegral z)
    (edgeIntegral (bank false false z) (bank true false z)) ?_ (field_flow hf h)
  filter_upwards [value_ae h, first_ae h false,first_ae h true,cmul_ae (valL z),xmul_ae (valL z),
    ymul_ae (valL z)] with p v x y c r t
  rw [field_div (hf p.1) p,c,r,t,v,x,y]

theorem Gauss.gradient (a : Gauss) (hf : ∀ i, ContDiff ℝ 2 (f i)) (h : HasJet f z) :
    GradFlux z := by
  unfold GradFlux
  symm
  refine a.evaluate (fun i => radialField (vSq (f i))) (fun i => grad_diff (hf i))
    (gradIntegral z) (plus (edgeIntegral (bank false true z) (bank true true z))
      (edgeIntegral (tanL false z) (tanL true z))) ?_ (grad_flow hf h)
  filter_upwards [first_ae h false,first_ae h true,second_ae h false false,second_ae h false true,
    second_ae h true false,second_ae h true true,cmul_ae (grad false z),cmul_ae (grad true z),
    xmul_ae (grad false z),ymul_ae (grad false z),xmul_ae (grad true z),ymul_ae (grad true z)]
    with p x y j k l m c d i r s t
  rw [grad_div (hf p.1) p,c,d,i,r,s,t,x,y,j,k,l,m]

theorem Gauss.smooth (a : Gauss) : SmoothLaws where
  parts := by
    rintro z ⟨f,hf,h⟩ w ⟨u,hu,k⟩
    exact a.green hf hu h k
  field := by
    rintro z ⟨f,hf,h⟩
    exact a.field hf h
  gradient := by
    rintro z ⟨f,hf,h⟩
    exact a.gradient hf h

theorem Gauss.laws (a : Gauss) : Laws := a.smooth.extend closure_jets

#print axioms Gauss.green
#print axioms Gauss.field
#print axioms Gauss.gradient
#print axioms Gauss.laws
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken

