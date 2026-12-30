import NStokes

/-! # Invariant calculus on the disk
The pairing, divergence, curl and rotation of one-forms for the hyperbolic metric commute
with conformal charts. So they are invariant under the deck group, and may be computed
at the centre of a chart, where the metric has no first derivative. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut.Stokes
open MeasureTheory Filter Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
open Hurwitz DeckFrame Symmetry.Projective ComplexColumn _root_.Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000

theorem two_three : (2 : WithTop ℕ∞) ≤ 3 := by exact_mod_cast (by norm_num : (2:ℕ) ≤ 3)
theorem one_three : (1 : WithTop ℕ∞)+1 ≤ 3 := by rw [one_add_one_eq_two]; exact two_three

/-- A conformal chart of the disk, which preserves the orientation when `e` is true. -/
structure Conformal (e : Bool) (φ : ℂ → ℂ) : Prop where
  smooth : ∀ z, ‖z‖ < 1 → ContDiffAt ℝ 3 φ z
  inside : ∀ z, ‖z‖ < 1 → ‖φ z‖ < 1
  scale : ∀ z, ‖z‖ < 1 → ∃ a : ℂ, (∀ v, fderiv ℝ φ z v = a*direct e v) ∧ ‖a‖*factor z = factor (φ z)

open private slope slope_norm from XTransfer
theorem conformal_motion (q : Motion) (e : Bool) : Conformal e (q.atZ ∘ direct e) := by
  let L := (direct e).toContinuousLinearEquiv.toContinuousLinearMap
  have k {z : ℂ} (h : ‖z‖ < 1) : ‖direct e z‖ < 1 := by rwa [direct_norm]
  refine ⟨fun z h => ?_,fun z h => q.maps (k h),fun z h => ⟨_root_.deriv q.atZ (direct e z),fun v => ?_,?_⟩⟩
  · have a : ContDiffAt ℂ 3 q.atZ (L z) := by
      unfold Motion.atZ
      refine ContDiffAt.div ?_ ?_ (q.den_ne (k h))
      · exact contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)
      · exact contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_const.mul contDiffAt_id))
    exact (a.restrict_scalars ℝ).comp z L.contDiff.contDiffAt
  · have d := (((q.jac (k h)).hasFDerivAt.restrictScalars ℝ).comp z L.hasFDerivAt).fderiv
    have d' : fderiv ℝ (q.atZ ∘ direct e) z = _ := d
    rw [d',(q.jac (k h)).deriv]
    change direct e v*_ = _
    ring
  · have n : ‖_root_.deriv q.atZ (direct e z)‖ = q.scaleAt (direct e z) := by
      rw [(q.jac (k h)).deriv]; exact slope_norm q _
    rw [n,factor,Function.comp_apply,factor,q.boundaryScale (k h),direct_norm]; ring

theorem conformal_deck (q : Motion) : Conformal true q.atZ := by
  have := conformal_motion q true
  rwa [show (q.atZ ∘ direct true) = q.atZ from funext fun z => rfl] at this

theorem Conformal.congr {e : Bool} {φ ψ : ℂ → ℂ} (h : Conformal e φ) (k : ∀ z, ‖z‖ < 1 → ψ z = φ z) : Conformal e ψ := by
  have near {z : ℂ} (hz : ‖z‖ < 1) : ψ =ᶠ[𝓝 z] φ := by
    filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hz)] with w hw using k w hw
  exact ⟨fun z hz => (h.smooth z hz).congr_of_eventuallyEq (near hz),fun z hz => by rw [k z hz]; exact h.inside z hz,
    fun z hz => by rw [(near hz).fderiv_eq,k z hz]; exact h.scale z hz⟩

theorem conformal_place (i : Face) : Conformal (item i).sign (place i) :=
  (conformal_motion _ _).congr fun _ hz => as_motion i hz

variable {u : UpperUniformization} {g : ℝ}
theorem conformal_center (s : ScalarInputs u g) (x : Faces) : Conformal (item x.1).sign (centerChart s x) := conformal_motion _ _

/-! ### The operations -/

/-- The inner product of two one-forms. -/
def pair (α β : Form) (z : ℂ) : ℝ := factor z^2*(α z 1*β z 1+α z Complex.I*β z Complex.I)
def divergence (α : Form) (z : ℂ) : ℝ := factor z^2*(fderiv ℝ α z 1 1+fderiv ℝ α z Complex.I Complex.I)
def curl (α : Form) (z : ℂ) : ℝ := factor z^2*(fderiv ℝ α z 1 Complex.I-fderiv ℝ α z Complex.I 1)
def star (α : Form) : Form := fun z => (α z).comp ((ContinuousLinearMap.mul ℝ ℂ) Complex.I)
def times (f : ℂ → ℝ) (α : Form) : Form := fun z => f z • α z
theorem star_apply (α : Form) (z v : ℂ) : star α z v = α z (Complex.I*v) := rfl

def sgn (e : Bool) : ℝ := if e then 1 else -1
theorem sgn_sq (e : Bool) : sgn e*sgn e = 1 := by cases e <;> norm_num [sgn]

theorem split (α : ℂ →L[ℝ] ℝ) (v : ℂ) : α v = v.re*α 1+v.im*α Complex.I := by
  have d : v = v.re • (1:ℂ)+v.im • Complex.I := by apply Complex.ext <;> simp
  conv_lhs => rw [d]
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem direct_one (e : Bool) : direct e 1 = 1 := by rw [direct_value]; split <;> simp
theorem direct_I (e : Bool) : direct e Complex.I = (sgn e : ℂ)*Complex.I := by rw [direct_value]; cases e <;> simp [sgn]

namespace Conformal
variable {e : Bool} {φ : ℂ → ℂ} (h : Conformal e φ) {z : ℂ} (hz : ‖z‖ < 1)
include h hz

theorem turn (v : ℂ) : fderiv ℝ φ z (Complex.I*v) = sgn e • (Complex.I*fderiv ℝ φ z v) := by
  obtain ⟨a,d,_⟩ := h.scale z hz
  rw [d,d,direct_mul,direct_I,Complex.real_smul]; ring

/-- Two bilinear identities for the derivative of a conformal map. -/
theorem metric (B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) :
    factor z^2*(B (fderiv ℝ φ z 1) (fderiv ℝ φ z 1)+B (fderiv ℝ φ z Complex.I) (fderiv ℝ φ z Complex.I)) =
      factor (φ z)^2*(B 1 1+B Complex.I Complex.I) ∧
    factor z^2*(B (fderiv ℝ φ z 1) (fderiv ℝ φ z Complex.I)-B (fderiv ℝ φ z Complex.I) (fderiv ℝ φ z 1)) =
      sgn e*(factor (φ z)^2*(B 1 Complex.I-B Complex.I 1)) := by
  obtain ⟨a,d,n⟩ := h.scale z hz
  have n2 : (a.re^2+a.im^2)*factor z^2 = factor (φ z)^2 := by
    rw [←n,mul_pow,Complex.sq_norm,Complex.normSq_apply]; ring
  have t := h.turn hz 1
  rw [mul_one] at t
  have D1 : fderiv ℝ φ z 1 = a := by rw [d,direct_one,mul_one]
  rw [t,D1]
  have l (v w : ℂ) : B v w = v.re*(w.re*B 1 1+w.im*B 1 Complex.I)+v.im*(w.re*B Complex.I 1+w.im*B Complex.I Complex.I) := by
    rw [split (B v)]
    have (w : ℂ) : B v w = v.re*B 1 w+v.im*B Complex.I w := split (B.flip w) v
    rw [this 1,this Complex.I]; ring
  have q := sgn_sq e
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [l a a,l (Complex.I*a) (Complex.I*a),l a (Complex.I*a),l (Complex.I*a) a]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,zero_add,add_zero]
  constructor
  · rw [←n2]; linear_combination factor z^2*(a.im^2*B 1 1-a.im*a.re*B 1 Complex.I-a.re*a.im*B Complex.I 1+a.re^2*B Complex.I Complex.I)*q
  · rw [←n2]; ring

theorem pair_comp (α β : Form) : pair α β (φ z) = pair (pull φ α) (pull φ β) z := by
  have := (h.metric hz ((ContinuousLinearMap.mul ℝ ℝ).bilinearComp (α (φ z)) (β (φ z)))).1
  exact this.symm

theorem star_pull (α : Form) : pull φ (star α) z = sgn e • star (pull φ α) z := by
  ext v
  change α (φ z) (Complex.I*fderiv ℝ φ z v) = sgn e*α (φ z) (fderiv ℝ φ z (Complex.I*v))
  rw [h.turn hz,map_smul,smul_eq_mul,←mul_assoc,sgn_sq,one_mul]

theorem second (α : Form) (dα : DifferentiableAt ℝ α (φ z)) (v w : ℂ) :
    fderiv ℝ (pull φ α) z v w = fderiv ℝ α (φ z) (fderiv ℝ φ z v) (fderiv ℝ φ z w)+α (φ z) (secondAt φ z v w) := by
  have c := h.smooth z hz
  have a := dα.hasFDerivAt.comp z (c.differentiableAt (by norm_num)).hasFDerivAt
  have b := ((c.fderiv_right (m:=1) one_three).differentiableAt le_rfl).hasFDerivAt
  have := (a.clm_comp b).fderiv
  rw [show pull φ α = fun y => ((α ∘ φ) y).comp (fderiv ℝ φ y) from rfl,this]
  simp [secondAt]; ring

theorem harmonic : secondAt φ z Complex.I Complex.I = -secondAt φ z 1 1 := by
  have c := h.smooth z hz
  have b := ((c.fderiv_right (m:=1) one_three).differentiableAt le_rfl).hasFDerivAt
  have k (v : ℂ) : secondAt φ z v Complex.I = sgn e • (Complex.I*secondAt φ z v 1) := by
    have l : (fun y => fderiv ℝ φ y Complex.I) =ᶠ[𝓝 z] fun y => sgn e • (Complex.I*fderiv ℝ φ y 1) := by
      filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds hz)] with y hy
      have := h.turn (z:=y) hy 1
      rwa [mul_one] at this
    have p := (b.clm_apply (hasFDerivAt_const Complex.I z)).fderiv
    have q := (((b.clm_apply (hasFDerivAt_const (1:ℂ) z)).const_mul Complex.I).const_smul (sgn e)).fderiv
    have m := l.fderiv_eq (𝕜:=ℝ)
    rw [p,q] at m
    have := DFunLike.congr_fun m v
    simpa [secondAt] using this
  have c2 : ContDiffAt ℝ 2 φ z := c.of_le two_three
  rw [k,second_symm c2 Complex.I 1,k]
  simp only [Complex.real_smul]
  have q : ((sgn e:ℝ):ℂ)*(sgn e:ℝ) = 1 := by exact_mod_cast sgn_sq e
  linear_combination (Complex.I^2*secondAt φ z 1 1)*q+secondAt φ z 1 1*Complex.I_sq

theorem div_comp (α : Form) (dα : DifferentiableAt ℝ α (φ z)) : divergence α (φ z) = divergence (pull φ α) z := by
  have m := (h.metric hz (fderiv ℝ α (φ z))).1
  rw [divergence,divergence,h.second hz α dα,h.second hz α dα,h.harmonic hz,map_neg,←m]; ring

theorem curl_comp (α : Form) (dα : DifferentiableAt ℝ α (φ z)) : curl α (φ z) = sgn e*curl (pull φ α) z := by
  have m := (h.metric hz (fderiv ℝ α (φ z))).2
  have c2 : ContDiffAt ℝ 2 φ z := (h.smooth z hz).of_le two_three
  rw [curl,curl,h.second hz α dα,h.second hz α dα,second_symm c2 1 Complex.I]
  have q := sgn_sq e
  linear_combination -sgn e*m-(factor (φ z)^2*(fderiv ℝ α (φ z) 1 Complex.I-fderiv ℝ α (φ z) Complex.I 1))*q

theorem grad_comp {f : ℂ → ℝ} (d : DifferentiableAt ℝ f (φ z)) : pull φ (fderiv ℝ f) z = fderiv ℝ (f ∘ φ) z :=
  (fderiv_comp z d ((h.smooth z hz).differentiableAt (by norm_num))).symm

omit h hz in
theorem times_comp (f : ℂ → ℝ) (α : Form) : pull φ (times f α) z = times (f ∘ φ) (pull φ α) z := rfl
end Conformal

#print axioms Conformal.div_comp
#print axioms Conformal.curl_comp
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut.Stokes
