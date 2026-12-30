import NLaws
import YFoundation

/-! # The test fields of the quartic
Three derivatives of the eigenfunctions make their gradients regular invariant fields. The
real laws extend to complex functions, since they are bilinear in the pair of functions. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut.Stokes
open MeasureTheory Filter Atlas Broken WeakJet
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
open Hurwitz DeckFrame Symmetry.Projective ComplexColumn _root_.Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
variable {u : UpperUniformization} {g : ℝ} (s : ScalarInputs u g)

/-- Interior regularity of eigenfunctions, to the third order. -/
def ThirdOrder : Prop := ∀ n, ContDiffOn ℝ 3 (diskRead u (s.spectrum.f n)) (ball (0:ℂ) 1)

theorem read_periodic (f : KleinCurve → ℝ) : Periodic (diskRead u f) := fun k hk z hz =>
  (period u f z (k.atZ z) hz (k.maps hz) ⟨k,hk,rfl⟩).symm

theorem on_regular {n : WithTop ℕ∞} {f : ℂ → ℝ} (h : ContDiffOn ℝ n f (ball (0:ℂ) 1)) : Regular n f := fun _ hz =>
  h.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))

theorem gradient_flow (n : ℕ) (x : Faces) : gradientJet s n x = flowOf s (fderiv ℝ (diskRead u (s.spectrum.f n))) x := by
  have e := local_grad s (on_regular (s.spectrum.smooth n)).weaken x
  simp only [flowOf,jet0,e.self_of_nhds,e.fderiv_eq]; rfl

theorem gradient_regular (h : ThirdOrder s) (n : ℕ) : Smooth 2 (fderiv ℝ (diskRead u (s.spectrum.f n))) := fun z hz =>
  (on_regular (h n) z hz).fderiv_right (m:=2) (by rw [two_add_one_eq_three])

/-- The vector tests, from Stokes' theorem and the regularity of the eigenfunctions. -/
def core (h : ThirdOrder s) : CoreData s where
  tests := regularTests s
  bochner := bochner_on s s.divergence
  gradients n := by
    obtain ⟨w,m,e⟩ := regular_mem s ((read_periodic _).grad (on_regular (s.spectrum.smooth n)).weaken) (gradient_regular s h n)
    exact ⟨w,m,e.trans (.of_forall fun x => (gradient_flow s n x).symm)⟩
  adjoint v hv n w hw := by
    have z := adjoint_real s s.divergence (read_periodic (s.spectrum.f n)) (on_regular (s.spectrum.smooth n))
      ⟨v,(regularTests s).le_topologicalClosure hv⟩
    have i1 := L2.integrable_inner (𝕜:=ℝ) (X v) (X w)
    have i2 := L2.integrable_inner (𝕜:=ℝ) (Y v) (Y w)
    have i3 := L2.integrable_inner (𝕜:=ℝ) (div v) (s.spectrum.cutBasis n)
    rw [eq_neg_iff_add_eq_zero]
    simp only [L2.inner_def]
    rw [←integral_add i1 i2,←integral_add (i1.add'' i2) i3,←z]
    refine integral_congr_ae ?_
    filter_upwards [hw,X_ae v,X_ae w,Y_ae v,Y_ae w,div_ae v,s.spectrum.on_faces n] with x h0 h1 h2 h3 h4 h5 h6
    rw [h1,h2,h3,h4,h5,h6,h0,gradient_flow]
    simp [value]; ring

/-! ### Complex functions -/

def realJet (f : ℂ → ℝ) (x : Faces) : Gauge.Jet :=
  let a := flowOf s (fderiv ℝ f) x
  ⟨value f x,a.x,a.y,a.xx,a.xy,a.yy⟩
def mix (a b : Gauge.Jet) : Gauge.Jet :=
  ⟨a.f+Complex.I*b.f,a.u+Complex.I*b.u,a.v+Complex.I*b.v,a.xx+Complex.I*b.xx,a.xy+Complex.I*b.xy,a.yy+Complex.I*b.yy⟩

/-- Jets of invariant complex functions with two continuous derivatives. -/
def SmoothJet (F : Faces → Gauge.Jet) : Prop := ∃ f k : ℂ → ℝ, Periodic f ∧ Regular 2 f ∧ Periodic k ∧ Regular 2 k ∧
  F =ᵐ[μ] fun x => mix (realJet s f x) (realJet s k x)

theorem flow_neg {f : ℂ → ℝ} (x : Faces) : flowOf s (fderiv ℝ (fun z => -f z)) x =
    let a := flowOf s (fderiv ℝ f) x; ⟨-a.x,-a.y,-a.xx,-a.xy,-a.yx,-a.yy⟩ := by
  have e : fderiv ℝ (fun z => -f z) = fun z => -fderiv ℝ f z := by funext z; exact fderiv_neg
  have l : local_ s (fun z => -fderiv ℝ f z) x = fun z => -local_ s (fderiv ℝ f) x z := by
    funext z; exact ContinuousLinearMap.neg_comp _ _
  simp only [flowOf,jet0,e,l,fderiv_neg]
  simp [neg_div]

theorem smooth_star {F : Faces → Gauge.Jet} (h : SmoothJet s F) : SmoothJet s (fun x => (F x).star) := by
  obtain ⟨f,k,pf,df,pk,dk,e⟩ := h
  refine ⟨f,fun z => -k z,pf,df,fun m hm z hz => congrArg Neg.neg (pk m hm z hz),fun z hz => (dk z hz).neg,?_⟩
  filter_upwards [e] with x hx
  rw [hx]
  simp only [realJet,mix,Gauge.Jet.star,flow_neg,value]
  simp

theorem vanish_add {F G : Faces → ℂ} (a : Gauge.Vanishes μ F) (b : Gauge.Vanishes μ G) : Gauge.Vanishes μ (fun x => F x+G x) :=
  ⟨a.1.add b.1,by rw [integral_add a.1 b.1,a.2,b.2,add_zero]⟩
theorem vanish_mul {F : Faces → ℂ} (c : ℂ) (a : Gauge.Vanishes μ F) : Gauge.Vanishes μ (fun x => c*F x) :=
  ⟨a.1.const_mul c,by rw [integral_const_mul,a.2,mul_zero]⟩
theorem vanish_real {F : Faces → ℝ} (h : Integrable F μ ∧ (∫ x, F x ∂μ) = 0) : Gauge.Vanishes μ (fun x => (F x:ℂ)) :=
  ⟨h.1.ofReal,integral_ofReal.trans (by rw [h.2]; exact Complex.ofReal_zero)⟩

/-- A bilinear law for real functions holds for complex ones. -/
theorem bilinear (B : Faces → Gauge.Jet → Gauge.Jet → ℂ)
    (left : ∀ x a b c, B x (mix a b) c = B x a c+Complex.I*B x b c) (right : ∀ x a b c, B x c (mix a b) = B x c a+Complex.I*B x c b)
    (real : ∀ f k, Periodic f → Regular 2 f → Periodic k → Regular 2 k → Gauge.Vanishes μ fun x => B x (realJet s f x) (realJet s k x))
    {F K : Faces → Gauge.Jet} (hF : SmoothJet s F) (hK : SmoothJet s K) : Gauge.Vanishes μ fun x => B x (F x) (K x) := by
  obtain ⟨a,b,pa,da,pb,db,e⟩ := hF
  obtain ⟨c,d,pc,dc,pd,dd,l⟩ := hK
  have z := vanish_add (vanish_add (real a c pa da pc dc) (vanish_mul Complex.I (real a d pa da pd dd)))
    (vanish_mul Complex.I (vanish_add (real b c pb db pc dc) (vanish_mul Complex.I (real b d pb db pd dd))))
  have q : (fun x => B x (F x) (K x)) =ᵐ[μ] fun x => (B x (realJet s a x) (realJet s c x)+Complex.I*B x (realJet s a x) (realJet s d x))+
      Complex.I*(B x (realJet s b x) (realJet s c x)+Complex.I*B x (realJet s b x) (realJet s d x)) := by
    filter_upwards [e,l] with x h k
    rw [h,k,left,right,right]
  exact ⟨z.1.congr q.symm,by rw [integral_congr_ae q]; exact z.2⟩

variable (v : (regularTests s).topologicalClosure) {F K : Faces → Gauge.Jet} (hF : SmoothJet s F) (hK : SmoothJet s K)
include hF hK

theorem green_law : Gauge.Vanishes μ fun x => Gauge.green (WeakJet.read v x) (F x) (K x) := by
  refine bilinear s (fun x a b => Gauge.green (WeakJet.read v x) a b) (fun x a b c => ?_) (fun x a b c => ?_) (fun f k pf df pk dk => ?_) hF hK
  · simp only [Gauge.green,mix]; ring
  · simp only [Gauge.green,mix]; ring
  · have := vanish_real (green_real s s.divergence pf pk df dk v)
    refine cast (congrArg (Gauge.Vanishes μ) (funext fun x => ?_)) this
    simp only [Gauge.green,realJet]; push_cast; ring

theorem grad_law : Gauge.Vanishes μ fun x => Gauge.driftGrad (WeakJet.read v x) (F x) (K x)+
    divW (WeakJet.read v x)*((F x).u*(K x).u+(F x).v*(K x).v) := by
  refine bilinear s (fun x a b => Gauge.driftGrad (WeakJet.read v x) a b+divW (WeakJet.read v x)*(a.u*b.u+a.v*b.v))
    (fun x a b c => ?_) (fun x a b c => ?_) (fun f k pf df pk dk => ?_) hF hK
  · simp only [Gauge.driftGrad,mix]; ring
  · simp only [Gauge.driftGrad,mix]; ring
  · have := vanish_real (grad_real s s.divergence pf pk df dk v)
    refine cast (congrArg (Gauge.Vanishes μ) (funext fun x => ?_)) this
    simp only [Gauge.driftGrad,divW,realJet]; push_cast; ring

theorem val_law : Gauge.Vanishes μ fun x => Gauge.driftVal (WeakJet.read v x) (F x) (K x)+
    divW (WeakJet.read v x)*((F x).f*(K x).f) := by
  refine bilinear s (fun x a b => Gauge.driftVal (WeakJet.read v x) a b+divW (WeakJet.read v x)*(a.f*b.f))
    (fun x a b c => ?_) (fun x a b c => ?_) (fun f k pf df pk dk => ?_) hF hK
  · simp only [Gauge.driftVal,mix]; ring
  · simp only [Gauge.driftVal,mix]; ring
  · have := vanish_real (val_real s s.divergence pf pk df dk v)
    refine cast (congrArg (Gauge.Vanishes μ) (funext fun x => ?_)) this
    simp only [Gauge.driftVal,divW,realJet]; push_cast; ring

#print axioms core
#print axioms green_law
#print axioms grad_law
#print axioms val_law
#print axioms smooth_star
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut.Stokes
