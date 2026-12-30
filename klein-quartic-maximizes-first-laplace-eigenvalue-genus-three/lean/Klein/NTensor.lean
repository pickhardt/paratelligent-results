import NComponent

/-! # Trace-free tensors on the quartic
A coefficient which transforms as a quadratic differential in the centred disks defines one
tensor on the hyperbolic plane, invariant under the deck group. Coefficients at a point of
the cut are only compared where the point has one lift, and this set is dense. -/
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

open private close_eq from XMotion
open private right_inverse from XTransfer

/-- The tiling whose disks are used, and its choice of centres. -/
def tiled := (s.analysis.realized u).tiling
def pick := (tiled s).measure.selection (tiled s).chambers.trace
theorem disks_eq : (generator s).seed.disks = (pick s).disks := rfl

theorem image_center (x : Faces) {z : ℂ} (hz : ‖z‖ < 1) : (tiled s).chambers.layout.site x z = centerChart s x z :=
  ((tiled s).chambers.layout.frame_site x hz).symm

theorem same_related (x y : Faces) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    SamePoint ((tiled s).chambers.layout.image x z) ((tiled s).chambers.layout.image y w) ↔ Related gamma (centerChart s x z) (centerChart s y w) := by
  rw [←image_center s x hz,←image_center s y hw]
  exact (tiled s).chambers.layout.cover.fibers _ _ ((tiled s).chambers.layout.site_in x hz) ((tiled s).chambers.layout.site_in y hw)

/-- Two related curves in the disk which agree at a point agree near it. -/
theorem related_curves {f k : ℝ → ℂ} (cf : ContinuousAt f 0) (ck : ContinuousAt k 0) (hf : ‖f 0‖ < 1) (e : f 0 = k 0)
    (r : ∀ᶠ t in 𝓝 0, Related gamma (f t) (k t)) : f =ᶠ[𝓝 0] k := by
  have hk : ‖k 0‖ < 1 := e ▸ hf
  have m : ContinuousAt (fun t => (1-‖f t‖^2)*(1-‖k t‖^2)-‖f t-k t‖^2) 0 :=
    ((continuousAt_const.sub (cf.norm.pow 2)).mul (continuousAt_const.sub (ck.norm.pow 2))).sub ((cf.sub ck).norm.pow 2)
  have p : 0 < (1-‖f 0‖^2)*(1-‖k 0‖^2)-‖f 0-k 0‖^2 := by
    have : 0 < 1-‖k 0‖^2 := by nlinarith only [hk,norm_nonneg (k 0)]
    simpa [e] using mul_pos this this
  filter_upwards [r,cf.norm.eventually (gt_mem_nhds hf),ck.norm.eventually (gt_mem_nhds hk),m.eventually (lt_mem_nhds p)] with t a b c d
  exact close_eq b c a (sub_pos.mp d)

/-! ### Points with one lift -/

theorem point_related (x : Faces) {z : ℂ} (hz : ‖z‖ < 1) : Related gamma (centerChart s ((pick s).disks.pt x z) 0) (centerChart s x z) :=
  (same_related s _ x zero_in hz).mp ((pick s).locate x hz)

/-- A point of the cut which is the only one in its orbit. -/
def Single (p : Faces) : Prop := ∀ y : Faces, Related gamma (centerChart s y 0) (centerChart s p 0) → y = p

theorem single_near (x : Faces) : ∃ t : ℕ → ℂ, Tendsto t atTop (𝓝 0) ∧ ∀ n, Single s ((pick s).disks.pt x (t n)) := by
  have dense := ((pick s).quartic (tiled s).fundamental).dense_of_ae
    ((pick s).ordinary (tiled s).fundamental ((tiled s).measure.faces (tiled s).chambers.trace))
  obtain ⟨t,ht,h⟩ := dense x
  refine ⟨t,ht,fun n y r => h n y ?_⟩
  change SamePoint (facePath (pick s).disks _ y 0) (facePath (pick s).disks _ _ 0)
  have a (v : Faces) : facePath (pick s).disks ((pick s).quartic (tiled s).fundamental).P v 0 = (tiled s).chambers.layout.point v := (pick s).at_center v
  rw [a,a]
  exact (same_related s _ _ zero_in zero_in).mpr r

/-- The inverse of a centred chart. -/
theorem chart_inverse (x : Faces) : ∃ ψ : ℂ → ℂ, (∀ w, ‖w‖ < 1 → ‖ψ w‖ < 1 ∧ centerChart s x (ψ w) = w ∧ ContDiffAt ℝ 3 ψ w) ∧
    ∀ z, ‖z‖ < 1 → ψ (centerChart s x z) = z := by
  let f := (tiled s).chambers.layout.frame x
  let e := (item x.1).sign
  obtain ⟨r,hr⟩ := right_inverse f
  have tw (z : ℂ) : direct e (direct e z) = z := by cases e <;> simp [direct_value]
  have cc (z : ℂ) : centerChart s x z = f.atZ (direct e z) := rfl
  have a (w : ℂ) (hw : ‖w‖ < 1) : ‖direct e (r.atZ w)‖ < 1 ∧ centerChart s x (direct e (r.atZ w)) = w := by
    refine ⟨by rw [direct_norm]; exact r.maps hw,?_⟩
    rw [cc,tw]; exact hr w hw
  refine ⟨fun w => direct e (r.atZ w),fun w hw => ⟨(a w hw).1,(a w hw).2,?_⟩,fun z hz => ?_⟩
  · exact (direct e).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp w ((conformal_deck r).smooth w hw)
  · have h := (conformal_center s x).inside z hz
    have k := (a _ h).2
    rw [cc,cc] at k
    have i := f.injective_at (by rw [direct_norm]; exact (a _ h).1) (by rw [direct_norm]; exact hz) k
    exact (direct e).injective i

/-- Points with one lift are dense in every chart. -/
theorem single_dense (x : Faces) {z : ℂ} (hz : ‖z‖ < 1) :
    ∃ t : ℕ → ℂ, Tendsto t atTop (𝓝 z) ∧ ∀ᶠ n in atTop, ‖t n‖ < 1 ∧ Single s ((pick s).disks.pt x (t n)) := by
  obtain ⟨ψ,hψ,inv⟩ := chart_inverse s x
  let p := (pick s).disks.pt x z
  obtain ⟨k,hk,e⟩ := point_related s x hz
  obtain ⟨t,ht,h⟩ := single_near s p
  have cp := conformal_center s p
  have c0 : ContinuousAt (fun w => ψ (k.atZ (centerChart s p w))) 0 := by
    have a := (cp.smooth 0 zero_in).continuousAt
    have b := ((conformal_deck k).smooth _ (cp.inside 0 zero_in)).continuousAt
    have c := ((hψ _ (k.maps (cp.inside 0 zero_in))).2.2).continuousAt
    exact ContinuousAt.comp (f:=fun w => k.atZ (centerChart s p w)) c (ContinuousAt.comp (f:=centerChart s p) b a)
  have v : ψ (k.atZ (centerChart s p 0)) = z := by rw [e]; exact inv z hz
  refine ⟨fun n => ψ (k.atZ (centerChart s p (t n))),?_,?_⟩
  · have := c0.tendsto.comp ht
    rwa [v] at this
  · filter_upwards [ht.eventually (near_disk zero_in)] with n hn
    have i := k.maps (cp.inside _ hn)
    obtain ⟨j1,j2,_⟩ := hψ _ i
    refine ⟨j1,?_⟩
    have same : (pick s).disks.pt x (ψ (k.atZ (centerChart s p (t n)))) = (pick s).disks.pt p (t n) := by
      refine h n _ ?_
      have a := point_related s x j1
      rw [j2] at a
      have b := point_related s p hn
      have l := (conformal_center s ((pick s).disks.pt x (ψ (k.atZ (centerChart s p (t n)))))).inside 0 zero_in
      exact orbit_trans l a (orbit_trans i (orbit_symm (cp.inside _ hn) ⟨k,hk,rfl⟩)
        (orbit_symm ((conformal_center s _).inside 0 zero_in) b))
    rw [same]; exact h n

/-! ### The transformation law -/

/-- The factor of a centred chart. -/
def slopeAt (x : Faces) (z : ℂ) : ℂ := fderiv ℝ (centerChart s x) z 1

theorem slope_apply (x : Faces) {z : ℂ} (hz : ‖z‖ < 1) (v : ℂ) :
    fderiv ℝ (centerChart s x) z v = slopeAt s x z*direct (item x.1).sign v ∧ slopeAt s x z ≠ 0 := by
  obtain ⟨a,d,n⟩ := (conformal_center s x).scale z hz
  have e : slopeAt s x z = a := by rw [slopeAt,d,direct_one,mul_one]
  refine ⟨by rw [e,d],?_⟩
  rw [e]; rintro rfl
  rw [norm_zero,zero_mul] at n
  exact (Radial.factor_pos ((conformal_center s x).inside z hz)).ne' n.symm

/-- The coefficient of a tensor in the chart at `x`, moved to the plane. -/
def moved (q : Faces → ℂ → ℂ) (x : Faces) (z : ℂ) : ℂ := slopeAt s x z/conj (slopeAt s x z)*direct (item x.1).sign (diskTensor (q x) z)

/-- The hypothesis of the tensor law. -/
def Reads (m : Faces → ℂ) (q : Faces → ℂ → ℂ) : Prop := ∀ x z, ‖z‖ < 1 →
  (generator s).seed.disks.read x z (m ((generator s).seed.disks.pt x z)) = (generator s).seed.disks.factor x z*q x z

variable {s} {m : Faces → ℂ} {q : Faces → ℂ → ℂ}

theorem direct_conj (e : Bool) (z : ℂ) : direct e (conj z) = conj (direct e z) := by cases e <;> simp [direct_value]

theorem moved_value (h : Reads s m q) (x : Faces) {z : ℂ} (hz : ‖z‖ < 1) :
    let p := (pick s).disks.pt x z; let d := slopeAt s x z*direct (item x.1).sign ((pick s).turn x z)
    moved s q x z = d/conj d*direct (item p.1).sign (m p) := by
  intro p d
  have r := h x z hz
  have un := ((pick s).turn_good x hz).1
  let τ := (pick s).turn x z
  have uu : τ*conj τ = 1 := by rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,un]; norm_num
  have τ0 : conj τ ≠ 0 := right_ne_zero_of_mul_eq_one uu
  have a0 := (slope_apply s x hz 1).2
  have c0 : conj (slopeAt s x z) ≠ 0 := (map_ne_zero _).mpr a0
  have r' : (if (item x.1).sign = (item p.1).sign then conj (m p) else m p) = τ^2*(((1-‖z‖^2)^2:ℝ):ℂ)*q x z := r
  have key : direct (item x.1).sign (diskTensor (q x) z) = direct (item x.1).sign (τ^2)*direct (item p.1).sign (m p) := by
    have e1 : diskTensor (q x) z = τ^2*conj (if (item x.1).sign = (item p.1).sign then conj (m p) else m p) := by
      rw [r',diskTensor,map_mul,map_mul,map_pow,Complex.conj_ofReal,Complex.real_smul]
      linear_combination -(((1-‖z‖^2)^2:ℝ):ℂ)*conj (q x z)*(τ*conj τ+1)*uu
    rw [e1,direct_mul]
    congr 1
    cases (item x.1).sign <;> cases (item p.1).sign <;> simp [direct_value]
  have dd : direct (item x.1).sign τ*conj (direct (item x.1).sign τ) = 1 := by
    rw [←direct_conj,←direct_mul,uu,direct_one]
  have d0 : conj (direct (item x.1).sign τ) ≠ 0 := right_ne_zero_of_mul_eq_one dd
  have sq : direct (item x.1).sign (τ^2) = direct (item x.1).sign τ/conj (direct (item x.1).sign τ) := by
    rw [pow_two,direct_mul,eq_div_iff d0]
    linear_combination direct (item x.1).sign τ*dd
  rw [moved,key,sq]
  change _ = slopeAt s x z*direct (item x.1).sign τ/conj (slopeAt s x z*direct (item x.1).sign τ)*_
  rw [map_mul]
  field_simp
  ring

/-- At a point with one lift, the moved coefficient changes by the deck motion alone. -/
theorem moved_single (h : Reads s m q) (x y : Faces) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) {k : Motion} (hk : k ∈ gamma)
    (e : k.atZ (centerChart s x z) = centerChart s y w) (single : Single s ((pick s).disks.pt x z)) :
    let j := _root_.deriv k.atZ (centerChart s x z)
    moved s q y w = j/conj j*moved s q x z := by
  have cx := conformal_center s x
  have cy := conformal_center s y
  have same : (pick s).disks.pt y w = (pick s).disks.pt x z := by
    refine single _ ?_
    have a := point_related s y hw
    have b := point_related s x hz
    exact orbit_trans ((conformal_center s _).inside 0 zero_in) a
      (orbit_trans (cy.inside w hw) (orbit_symm (cx.inside z hz) ⟨k,hk,e⟩) (orbit_symm ((conformal_center s _).inside 0 zero_in) b))
  let σ := (pick s).turn x z
  let τ := (pick s).turn y w
  obtain ⟨uσ,aσ⟩ := (pick s).turn_good x hz
  obtain ⟨uτ,aτ⟩ := (pick s).turn_good y hw
  let f : ℝ → ℂ := fun t => k.atZ (centerChart s x (diskChange z σ t))
  let l : ℝ → ℂ := fun t => centerChart s y (diskChange w τ t)
  have z0 : diskChange z σ 0 = z := by simp [diskChange]
  have w0 : diskChange w τ 0 = w := by simp [diskChange]
  have d1 : HasDerivAt (fun t => centerChart s x (diskChange z σ t)) (fderiv ℝ (centerChart s x) z (scaleAt z σ)) 0 :=
    ((cx.smooth z hz).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (change_center z σ) z0.symm
  have d2 : HasDerivAt l (fderiv ℝ (centerChart s y) w (scaleAt w τ)) 0 :=
    ((cy.smooth w hw).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 (change_center w τ) w0.symm
  have d3 : HasDerivAt f (_root_.deriv k.atZ (centerChart s x z)*fderiv ℝ (centerChart s x) z (scaleAt z σ)) 0 := by
    have a := ((k.jac (cx.inside z hz)).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 d1 (by rw [z0])
    refine a.congr_deriv ?_
    simp [mul_comm]
  have small : ∀ᶠ t : ℝ in 𝓝 0, ‖(t:ℂ)‖ < 1 := (Complex.continuous_ofReal.norm.continuousAt (x:=(0:ℝ))).eventually (gt_mem_nhds (by simp))
  have f0 : f 0 = k.atZ (centerChart s x z) := by simp only [f,z0]
  have l0 : l 0 = centerChart s y w := by simp only [l,w0]
  have near := related_curves d3.continuousAt d2.continuousAt (by rw [f0]; exact k.maps (cx.inside z hz)) (by rw [f0,l0,e]) (by
    filter_upwards [small] with t ht
    have i1 := disk_inside hz uσ ht
    have i2 := disk_inside hw uτ ht
    have a := (same_related s _ x ht i1).mp (aσ t ht)
    have b := (same_related s _ y ht i2).mp (aτ t ht)
    rw [show (pick s).natural.pt y w = (pick s).natural.pt x z from same] at b
    exact orbit_trans (k.maps (cx.inside _ i1)) (orbit_symm (cx.inside _ i1) ⟨k,hk,rfl⟩)
      (orbit_trans (cx.inside _ i1) (orbit_symm ((conformal_center s _).inside _ ht) a) b))
  have dir := d3.unique (d2.congr_of_eventuallyEq near)
  rw [(slope_apply s x hz _).1,(slope_apply s y hw _).1] at dir
  have gap {v : ℂ} (hv : ‖v‖ < 1) : (0:ℝ) < 1-‖v‖^2 := by nlinarith only [hv,norm_nonneg v]
  have sc (v t : ℂ) (o : Bool) : direct o (scaleAt v t) = direct o t*((1-‖v‖^2:ℝ):ℂ) := by
    rw [scaleAt,direct_mul]; congr 1
    cases o <;> simp [direct_value]
  rw [sc,sc] at dir
  have vx := moved_value h x hz
  have vy := moved_value h y hw
  simp only at vx vy
  rw [same] at vy
  intro j
  rw [vx,vy]
  let dx := slopeAt s x z*direct (item x.1).sign σ
  let dy := slopeAt s y w*direct (item y.1).sign τ
  have rel : j*dx*((1-‖z‖^2:ℝ):ℂ) = dy*((1-‖w‖^2:ℝ):ℂ) := by
    simp only [j,dx,dy]; linear_combination dir
  have nz (o : Bool) {t : ℂ} (ht : ‖t‖ = 1) : direct o t ≠ 0 := by
    intro c; have := direct_norm o t; rw [c,norm_zero,ht] at this; exact zero_ne_one this
  have dx0 : dx ≠ 0 := mul_ne_zero (slope_apply s x hz 1).2 (nz _ uσ)
  have dy0 : dy ≠ 0 := mul_ne_zero (slope_apply s y hw 1).2 (nz _ uτ)
  have r1 : ((1-‖z‖^2:ℝ):ℂ) ≠ 0 := by exact_mod_cast (gap hz).ne'
  have r2 : ((1-‖w‖^2:ℝ):ℂ) ≠ 0 := by exact_mod_cast (gap hw).ne'
  have j0 : j ≠ 0 := by
    rintro c; rw [c,zero_mul,zero_mul] at rel; exact mul_ne_zero dy0 r2 rel.symm
  have rel' : conj j*conj dx*((1-‖z‖^2:ℝ):ℂ) = conj dy*((1-‖w‖^2:ℝ):ℂ) := by
    have := congrArg conj rel
    simpa only [map_mul,Complex.conj_ofReal] using this
  have c1 : conj dx ≠ 0 := (map_ne_zero _).mpr dx0
  have c2 : conj dy ≠ 0 := (map_ne_zero _).mpr dy0
  have c3 : conj j ≠ 0 := (map_ne_zero _).mpr j0
  have quo : dy/conj dy = j/conj j*(dx/conj dx) := by
    rw [div_mul_div_comm,div_eq_div_iff c2 (mul_ne_zero c3 c1)]
    apply mul_right_cancel₀ r1
    apply mul_right_cancel₀ r2
    linear_combination dy*((1-‖w‖^2:ℝ):ℂ)*rel'-conj dy*((1-‖w‖^2:ℝ):ℂ)*rel
  change dy/conj dy*_ = j/conj j*(dx/conj dx*_)
  rw [quo]; ring

#print axioms single_dense
#print axioms moved_value
#print axioms moved_single
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut.Stokes
