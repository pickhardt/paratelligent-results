import YFoundation

/-! # Stokes' theorem on the quartic
A one-form on the disk that is invariant under the deck group is pulled back to the
336 triangles. Across a wall the two pull-backs differ by a reflection, which fixes the
wall and reverses its normal. So the fluxes cancel, and the integral of the divergence is
zero. The only input is the divergence theorem on one triangle. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut.Stokes
open MeasureTheory Filter Atlas Broken
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
open Hurwitz DeckFrame Symmetry.Projective ComplexColumn _root_.Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000

abbrev Form := ℂ → ℂ →L[ℝ] ℝ

/-- The pull-back of a one-form. -/
def pull (φ : ℂ → ℂ) (ω : Form) : Form := fun z => (ω (φ z)).comp (fderiv ℝ φ z)

def Smooth (n : WithTop ℕ∞) (ω : Form) : Prop := ∀ z, ‖z‖ < 1 → ContDiffAt ℝ n ω z

/-- Invariance under the deck group. -/
def Invariant (ω : Form) : Prop := ∀ f ∈ gamma, ∀ z, ‖z‖ < 1 → pull f.atZ ω z = ω z

/-- Two curves with the same image on the surface give the same value. -/
theorem Invariant.curves {ω : Form} (h : Invariant ω) {a b : ℝ → ℂ} {v w : ℂ} (ha : HasDerivAt a v 0) (hb : HasDerivAt b w 0)
    (ia : ‖a 0‖ < 1) (ib : ‖b 0‖ < 1) (e : ∀ᶠ t in 𝓝 0, Related gamma (a t) (b t)) : ω (a 0) v = ω (b 0) w := by
  obtain ⟨k,hk,l⟩ := local_deck ha.continuousAt hb.continuousAt ia ib e
  have d := ((k.jac ia).differentiableAt.restrictScalars ℝ).hasFDerivAt
  have c : HasDerivAt b (fderiv ℝ k.atZ (a 0) v) 0 := (d.comp_hasDerivAt 0 ha).congr_of_eventuallyEq (l.mono fun _ h => h.symm)
  rw [hb.unique c,←h k hk (a 0) ia,←l.self_of_nhds]; rfl

theorem line (z v : ℂ) : HasDerivAt (fun t : ℝ => z+t • v) v 0 := Jet.affine z v

/-- Two charts of the same piece of the surface give the same form. -/
theorem Invariant.charts {ω : Form} (h : Invariant ω) {φ ψ : ℂ → ℂ} {z : ℂ} (dφ : DifferentiableAt ℝ φ z) (dψ : DifferentiableAt ℝ ψ z)
    (iφ : ‖φ z‖ < 1) (iψ : ‖ψ z‖ < 1) (e : ∀ᶠ w in 𝓝 z, Related gamma (φ w) (ψ w)) : pull φ ω z = pull ψ ω z := by
  ext v
  have p : z+(0:ℝ) • v = z := by simp
  have a := dφ.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line z v) p.symm
  have b := dψ.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line z v) p.symm
  have t := (line z v).continuousAt
  rw [ContinuousAt,p] at t
  have := h.curves a b (by simpa using iφ) (by simpa using iψ) (t.eventually e)
  simpa [pull] using this

/-! ### The triangles -/

theorem place_diffAt (i : Face) {z : ℂ} (hz : ‖z‖ < 1) : DifferentiableAt ℝ (place i) z :=
  (place_smooth i hz).differentiableAt (by norm_num)

theorem pull_smooth {ω : Form} (h : Smooth 1 ω) {φ : ℂ → ℂ} {z : ℂ} (hφ : ContDiffAt ℝ 2 φ z) (i : ‖φ z‖ < 1) :
    ContDiffAt ℝ 1 (pull φ ω) z :=
  ((h _ i).comp z (hφ.of_le (by norm_num))).clm_comp (hφ.fderiv_right (by norm_num))

/-- The components of the form in the orthonormal frame of a triangle. -/
def field (ω : Form) (i : Face) (j : Bool) (z : ℂ) : ℝ := factor z*pull (place i) ω z (Jet.direction j)

theorem factor_smooth (n : WithTop ℕ∞) : ContDiff ℝ n factor := by
  have : factor = fun z : ℂ => (1-‖z‖^2)/2 := rfl
  rw [this]; exact (contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _

theorem field_smooth {ω : Form} (h : Smooth 1 ω) (i : Face) (j : Bool) {z : ℂ} (hz : ‖z‖ < 1) : ContDiffAt ℝ 1 (field ω i j) z :=
  (factor_smooth 1).contDiffAt.mul ((pull_smooth h (place_smooth i hz) (place_in i hz)).clm_apply contDiffAt_const)

theorem normal_value (ω : Form) (i : Face) (s : Wall) (y : ℝ) :
    normalAt (field ω i) s y = factor (pt s y)*pull (place i) ω (pt s y) (Radial.outward s y) := by
  have d (v : ℂ) : v = v.re • (1:ℂ)+v.im • Complex.I := by apply Complex.ext <;> simp
  conv_rhs => rw [d (Radial.outward s y)]
  rw [map_add,map_smul,map_smul]
  simp only [normalAt,field,Jet.direction,smul_eq_mul,Bool.false_eq_true,if_false,if_true]; ring

/-- The two fluxes through a wall cancel. -/
theorem flux_cancel {ω : Form} (h : Invariant ω) (i : Face) (s : Wall) {y : ℝ} (hy : |y| ≤ 1) :
    normalAt (field ω i) s y+normalAt (field ω (reflect false s i)) s y = 0 := by
  rw [normal_value,normal_value]
  have r : ‖pt s y‖ < 1 := (Glass.pointRadius s y hy).trans_lt (by norm_num)
  have fixed := (Glass.transport s y true).1
  have key : pull (place (reflect false s i)) ω (pt s y) (dir s y) = -pull (place i) ω (pt s y) (dir s y) := by
    have a := line (pt s y) (dir s y)
    have b : HasDerivAt (Glass.change s ∘ along (pt s y) (dir s y)) (-dir s y) 0 := (Glass.transport s y true).2
    have a0 : pt s y+(0:ℝ) • dir s y = pt s y := by simp
    have b0 : (Glass.change s ∘ along (pt s y) (dir s y)) 0 = pt s y := by
      rw [Function.comp_apply,show along (pt s y) (dir s y) 0 = pt s y from a0]; exact fixed
    have p := (place_diffAt (reflect false s i) r).hasFDerivAt.comp_hasDerivAt_of_eq 0 a a0.symm
    have q := (place_diffAt i r).hasFDerivAt.comp_hasDerivAt_of_eq 0 b b0.symm
    have n : ∀ᶠ t : ℝ in 𝓝 0, ‖pt s y+t • dir s y‖ < 1 :=
      a.continuousAt.norm.eventually (gt_mem_nhds (by simpa using r))
    have m := h.curves p q (by simpa using place_in _ r) (by
      rw [Function.comp_apply,b0]; exact place_in _ r) (n.mono fun t ht => adjacent i s ht)
    simp only [Function.comp_apply,a0] at m
    rw [show Glass.change s (along (pt s y) (dir s y) 0) = pt s y from b0] at m
    simpa [pull] using m
  unfold Radial.outward
  split_ifs
  · rw [key]; ring
  · rw [map_neg,map_neg,key]; ring

theorem stokes_cut (gauss : ChamberGauss) {ω : Form} (h : Invariant ω) (d : Smooth 1 ω) :
    (∫ x : Faces, divAt (field ω x.1) x.2.val ∂μ) = 0 := by
  rw [gauss.all (field ω) fun i j z hz => field_smooth d i j hz]
  refine integral_eq_zero_of_ae (.of_forall fun p => ?_)
  exact flux_cancel h (segments.face p) (segments.wall p) (segments.range_y p)

#print axioms stokes_cut
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut.Stokes
