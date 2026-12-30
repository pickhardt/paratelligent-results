import NTensor

/-! # The divergence theorem for trace-free tensors
Contracting an invariant tensor with an invariant vector field gives an invariant form. Its
divergence at a centre is the pairing with the strain plus the divergence of the tensor. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut.Stokes
open MeasureTheory Filter Atlas Broken WeakJet
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
open Hurwitz DeckFrame Symmetry.Projective ComplexColumn _root_.Metric
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 37000
variable {u : UpperUniformization} {g : ℝ} {s : ScalarInputs u g} {m : Faces → ℂ} {q : Faces → ℂ → ℂ}

def RegularPart (q : Faces → ℂ → ℂ) : Prop := ∀ x, ContDiffOn ℝ 1 (q x) (ball (0:ℂ) 1)

theorem disk_smooth (r : RegularPart q) (x : Faces) {z : ℂ} (hz : ‖z‖ < 1) : ContDiffAt ℝ 1 (diskTensor (q x)) z := by
  have a := (r x).contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hz))
  have b : ContDiff ℝ 1 (fun w : ℂ => (1-‖w‖^2:ℝ)^2) := (contDiff_const.sub (contDiff_norm_sq ℝ)).pow 2
  exact b.contDiffAt.smul (Complex.conjCLE.contDiff.contDiffAt.comp z a)

theorem slope_smooth (x : Faces) {z : ℂ} (hz : ‖z‖ < 1) : ContDiffAt ℝ 1 (slopeAt s x) z :=
  (((conformal_center s x).smooth z hz).fderiv_right (m:=1) one_three).clm_apply contDiffAt_const

theorem moved_smooth (r : RegularPart q) (x : Faces) {z : ℂ} (hz : ‖z‖ < 1) : ContDiffAt ℝ 1 (moved s q x) z := by
  have a := slope_smooth (s:=s) x hz
  have c := Complex.conjCLE.contDiff.contDiffAt.comp z a
  have n : conj (slopeAt s x z) ≠ 0 := (map_ne_zero _).mpr (slope_apply s x hz 1).2
  have b := (direct (item x.1).sign).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp z (disk_smooth r x hz)
  refine ((a.mul (c.inv n)).mul b).congr_of_eventuallyEq (.of_forall fun w => ?_)
  rw [moved,div_eq_mul_inv]; rfl

/-- The law of change holds at every point, by density. -/
theorem moved_law (h : Reads s m q) (r : RegularPart q) (x y : Faces) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) {k : Motion} (hk : k ∈ gamma)
    (e : k.atZ (centerChart s x z) = centerChart s y w) :
    let j := _root_.deriv k.atZ (centerChart s x z)
    moved s q y w = j/conj j*moved s q x z := by
  have cx := conformal_center s x
  obtain ⟨ψ,hψ,inv⟩ := chart_inverse s y
  let χ : ℂ → ℂ := fun v => ψ (k.atZ (centerChart s x v))
  have χz : χ z = w := by simp only [χ,e]; exact inv w hw
  have good {v : ℂ} (hv : ‖v‖ < 1) := hψ _ (k.maps (cx.inside v hv))
  have K := (conformal_deck k).smooth _ (cx.inside z hz)
  have cχ : ContinuousAt χ z := ContinuousAt.comp (f:=fun v => k.atZ (centerChart s x v)) (good hz).2.2.continuousAt
    (ContinuousAt.comp (f:=centerChart s x) K.continuousAt (cx.smooth z hz).continuousAt)
  have dk (v : ℂ) (hv : ‖v‖ < 1) : _root_.deriv k.atZ v = fderiv ℝ k.atZ v 1 := by
    rw [((k.jac hv).hasFDerivAt.restrictScalars ℝ).fderiv,(k.jac hv).deriv]; simp
  have n0 : _root_.deriv k.atZ (centerChart s x z) ≠ 0 := by
    obtain ⟨b,hb,db⟩ := k.derivative (cx.inside z hz)
    rw [db.deriv]; exact hb
  have cj : ContinuousAt (fun v => _root_.deriv k.atZ (centerChart s x v)) z := by
    have a : ContinuousAt (fun v => fderiv ℝ k.atZ (centerChart s x v) 1) z :=
      ContinuousAt.comp (f:=centerChart s x) (g:=fun v => fderiv ℝ k.atZ v 1)
        ((K.fderiv_right (m:=1) one_three).clm_apply contDiffAt_const).continuousAt (cx.smooth z hz).continuousAt
    refine a.congr ?_
    filter_upwards [near_disk hz] with v hv using (dk _ (cx.inside v hv)).symm
  have L : ContinuousAt (fun v => moved s q y (χ v)) z :=
    ContinuousAt.comp (f:=χ) (g:=moved s q y) (by rw [χz]; exact (moved_smooth r y hw).continuousAt) cχ
  have R : ContinuousAt (fun v => _root_.deriv k.atZ (centerChart s x v)/conj (_root_.deriv k.atZ (centerChart s x v))*moved s q x v) z :=
    (cj.div (Complex.continuous_conj.continuousAt.comp cj) ((map_ne_zero _).mpr n0)).mul (moved_smooth r x hz).continuousAt
  obtain ⟨t,ht,st⟩ := single_dense s x hz
  have eq : (fun n => moved s q y (χ (t n))) =ᶠ[atTop] fun n =>
      _root_.deriv k.atZ (centerChart s x (t n))/conj (_root_.deriv k.atZ (centerChart s x (t n)))*moved s q x (t n) := by
    filter_upwards [st] with n hn
    exact moved_single h x y hn.1 (good hn.1).1 hk (good hn.1).2.1.symm hn.2
  have lim := tendsto_nhds_unique ((L.tendsto.comp ht).congr' eq) (R.tendsto.comp ht)
  simpa only [χz] using lim

/-! ### The tensor on the plane -/

theorem plane_tensor (h : Reads s m q) (r : RegularPart q) : ∃ T : ℂ → ℂ, (∀ w, ‖w‖ < 1 → ContDiffAt ℝ 1 T w) ∧
    (∀ x z, ‖z‖ < 1 → T (centerChart s x z) = moved s q x z) ∧
    ∀ k ∈ gamma, ∀ w, ‖w‖ < 1 → T (k.atZ w) = _root_.deriv k.atZ w/conj (_root_.deriv k.atZ w)*T w := by
  obtain ⟨x0⟩ := Layout.has_point s.analysis.tiling
  obtain ⟨ψ,hψ,_⟩ := chart_inverse s x0
  refine ⟨fun w => moved s q x0 (ψ w),fun w hw => ?_,fun x z hz => ?_,fun k hk w hw => ?_⟩
  · exact (moved_smooth r x0 (hψ w hw).1).comp w ((hψ w hw).2.2.of_le (by norm_num))
  · obtain ⟨k,hk,id⟩ := deck_id
    have i := (conformal_center s x).inside z hz
    have a := moved_law h r x x0 hz (hψ _ i).1 hk ((id _).trans (hψ _ i).2.1.symm)
    have d : _root_.deriv k.atZ (centerChart s x z) = 1 := by rw [show k.atZ = fun z => z from funext id]; exact _root_.deriv_id _
    simpa [d] using a
  · have a := moved_law h r x0 x0 (hψ w hw).1 (hψ _ (k.maps hw)).1 hk (by rw [(hψ w hw).2.1,(hψ _ (k.maps hw)).2.1])
    simpa only [(hψ w hw).2.1] using a

/-! ### Contraction -/

def bend : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  ((ContinuousLinearMap.compL ℝ ℂ ℂ ℂ).flip Complex.conjCLE.toContinuousLinearMap).comp (ContinuousLinearMap.mul ℝ ℂ)
theorem bend_apply (c v : ℂ) : bend c v = c*conj v := rfl
def contract (T : ℂ → ℂ) (α : Form) : Form := fun z => (α z).comp (bend (T z))
theorem contract_apply (T : ℂ → ℂ) (α : Form) (z v : ℂ) : contract T α z v = α z (T z*conj v) := rfl

theorem contract_smooth {T : ℂ → ℂ} {α : Form} (t : ∀ w, ‖w‖ < 1 → ContDiffAt ℝ 1 T w) (d : Smooth 1 α) : Smooth 1 (contract T α) := fun z hz =>
  (d z hz).clm_comp (bend.contDiff.contDiffAt.comp z (t z hz))

theorem contract_deriv {T : ℂ → ℂ} {α : Form} {z : ℂ} (t : DifferentiableAt ℝ T z) (d : DifferentiableAt ℝ α z) (v w : ℂ) :
    fderiv ℝ (contract T α) z v w = fderiv ℝ α z v (T z*conj w)+α z (fderiv ℝ T z v*conj w) := by
  have := (d.hasFDerivAt.clm_comp (bend.hasFDerivAt.comp z t.hasFDerivAt)).fderiv
  rw [show contract T α = fun y => (α y).comp ((bend ∘ T) y) from rfl,this]
  simp [bend_apply,add_comm]

theorem contract_invariant {T : ℂ → ℂ} {V : Form} (h : Invariant V)
    (t : ∀ k ∈ gamma, ∀ w, ‖w‖ < 1 → T (k.atZ w) = _root_.deriv k.atZ w/conj (_root_.deriv k.atZ w)*T w) : Invariant (contract T V) := fun k hk z hz => by
  obtain ⟨b,hb,db⟩ := k.derivative hz
  have fd (v : ℂ) : fderiv ℝ k.atZ z v = b*v := by rw [(db.hasFDerivAt.restrictScalars ℝ).fderiv]; simp [mul_comm]
  have nb : conj b ≠ 0 := (map_ne_zero _).mpr hb
  ext v
  have e := DFunLike.congr_fun (h k hk z hz) (T z*conj v)
  change V (k.atZ z) (fderiv ℝ k.atZ z (T z*conj v)) = V z (T z*conj v) at e
  change V (k.atZ z) (T (k.atZ z)*conj (fderiv ℝ k.atZ z v)) = V z (T z*conj v)
  rw [←e,t k hk z hz,db.deriv,fd,fd,(starRingEnd ℂ).map_mul]
  congr 1
  field_simp; ring

theorem contract_local {T : ℂ → ℂ} (V : Form) (t : ∀ x z, ‖z‖ < 1 → T (centerChart s x z) = moved s q x z) (x : Faces) :
    local_ s (contract T V) x =ᶠ[𝓝 0] contract (diskTensor (q x)) (local_ s V x) := by
  filter_upwards [near_disk zero_in] with z hz
  have a := slope_apply s x hz
  have n : conj (slopeAt s x z) ≠ 0 := (map_ne_zero _).mpr (a 1).2
  ext v
  change V (centerChart s x z) (T (centerChart s x z)*conj (fderiv ℝ (centerChart s x) z v)) =
    V (centerChart s x z) (fderiv ℝ (centerChart s x) z (diskTensor (q x) z*conj v))
  rw [t x z hz,(a v).1,(a _).1,direct_mul,direct_conj,(starRingEnd ℂ).map_mul,moved]
  congr 1
  field_simp; ring

theorem moved_zero (h : Reads s m q) (x : Faces) : diskTensor (q x) 0 = m x := by
  have a := h x 0 zero_in
  have c : (generator s).seed.disks.pt x 0 = x := (generator s).seed.disks.center x
  rw [c] at a
  simp only [ComplexTest.Trivialization.read,ComplexTest.Trivialization.factor,c,if_true,(generator s).seed.disks.identity] at a
  simp at a
  rw [diskTensor,←a]; simp

/-- The pointwise formula. -/
theorem contract_div (h : Reads s m q) (r : RegularPart q) {T : ℂ → ℂ} {V : Form} (d : Smooth 1 V) (dT : ∀ w, ‖w‖ < 1 → ContDiffAt ℝ 1 T w)
    (t : ∀ x z, ‖z‖ < 1 → T (centerChart s x z) = moved s q x z) (x : Faces) :
    divergence (contract T V) (place x.1 x.2.val) = flux (flowOf s V x) (m x) (q x) := by
  have dα := (local_smooth s d one_three x zero_in).differentiableAt le_rfl
  have D := (disk_smooth r x zero_in).differentiableAt le_rfl
  have p (v : ℂ) : _root_.deriv (diskTensor (q x) ∘ ComplexTest.Cartan.path 0 v) 0 = fderiv ℝ (diskTensor (q x)) 0 v := by
    have a : HasDerivAt (ComplexTest.Cartan.path 0 v) v 0 := by
      have b := (complex_path.mul_const v).const_add (0:ℂ)
      rw [one_mul] at b
      exact b
    exact (D.hasFDerivAt.comp_hasDerivAt_of_eq 0 a (by simp [ComplexTest.Cartan.path])).deriv
  rw [←(framesOf s).center x,local_div s (contract_smooth dT d) x zero_in,div_congr (contract_local V t x),divergence,factor_zero,
    contract_deriv D dα,contract_deriv D dα,moved_zero h]
  rw [split (fderiv ℝ (local_ s V x) 0 1) _,split (fderiv ℝ (local_ s V x) 0 Complex.I) _,split (local_ s V x 0) _,split (local_ s V x 0) (_*conj Complex.I)]
  have ip (a b : ℂ) : ⟪a,b⟫ = b.re*a.re+b.im*a.im := by change (b*conj a).re = _; simp
  simp only [flux,tensorDiv,p,ip,Gauge.strain,flowOf,jet0]
  simp
  ring

/-! ### The coefficient of the divergence is continuous -/

theorem flux_split (w : Gauge.Flow) (a : ℂ) (p : ℂ → ℂ) :
    flux w a p = a.re*(w.xx-w.yy)+a.im*(w.xy+w.yx)+w.x*(tensorDiv p).re+w.y*(tensorDiv p).im := by
  have ip (a b : ℂ) : ⟪a,b⟫ = b.re*a.re+b.im*a.im := by change (b*conj a).re = _; simp
  rw [flux,ip,Gauge.strain]; ring

theorem tensorDiv_cont (h : Reads s m q) (r : RegularPart q) (cm : Continuous m) :
    Continuous (fun x => (tensorDiv (q x)).re) ∧ Continuous (fun x => (tensorDiv (q x)).im) := by
  obtain ⟨T,dT,t,_⟩ := plane_tensor h r
  let A : Bool → Form := fun b _ => if b then Complex.imCLM else Complex.reCLM
  have dA (b : Bool) : Smooth 1 (A b) := fun z _ => contDiffAt_const
  let F := fun b x => flowOf s (A b) x
  let R := fun b x => (flowOf s (contract T (A b)) x).xx+(flowOf s (contract T (A b)) x).yy-
    ((m x).re*((F b x).xx-(F b x).yy)+(m x).im*((F b x).xy+(F b x).yx))
  have cF (b : Bool) := comp_cont s (dA b)
  have cR (b : Bool) : Continuous (R b) := by
    have e := comp_cont s (contract_smooth dT (dA b))
    exact ((e 2).add (e 5)).sub (((Complex.continuous_re.comp cm).mul ((cF b 2).sub (cF b 5))).add
      ((Complex.continuous_im.comp cm).mul ((cF b 3).add (cF b 4))))
  have eq (b : Bool) (x : Faces) : R b x = (F b x).x*(tensorDiv (q x)).re+(F b x).y*(tensorDiv (q x)).im := by
    have a := contract_div h r (dA b) dT t x
    rw [div_flow s (contract_smooth dT (dA b)),flux_split] at a
    simp only [R,F]; linarith only [a]
  let Δ := fun x => (F false x).x*(F true x).y-(F true x).x*(F false x).y
  have cΔ : Continuous Δ := ((cF false 0).mul (cF true 1)).sub ((cF true 0).mul (cF false 1))
  have nΔ (x : Faces) : Δ x ≠ 0 := by
    have a := slope_apply s x zero_in
    have a1 := (a 1).1
    have aI := (a Complex.I).1
    rw [direct_one,mul_one] at a1
    rw [direct_I] at aI
    have v : Δ x = sgn (item x.1).sign*((slopeAt s x 0).re^2+(slopeAt s x 0).im^2)/4 := by
      change (fderiv ℝ (centerChart s x) 0 1).re/2*((fderiv ℝ (centerChart s x) 0 Complex.I).im/2)-
        (fderiv ℝ (centerChart s x) 0 1).im/2*((fderiv ℝ (centerChart s x) 0 Complex.I).re/2) = _
      rw [a1,aI]; simp; ring
    have p : 0 < (slopeAt s x 0).re^2+(slopeAt s x 0).im^2 := by
      have := Complex.normSq_pos.mpr (a 1).2
      rw [Complex.normSq_apply] at this; nlinarith only [this]
    rw [v]
    cases (item x.1).sign <;> simp only [sgn,if_true,Bool.false_eq_true,if_false] <;> intro c <;> linarith only [c,p]
  constructor
  · refine ((((cR false).mul (cF true 1)).sub ((cR true).mul (cF false 1))).div cΔ nΔ).congr fun x => ?_
    change (R false x*(F true x).y-R true x*(F false x).y)/Δ x = _
    rw [div_eq_iff (nΔ x),eq,eq]; simp only [Δ]; ring
  · refine ((((cF false 0).mul (cR true)).sub ((cF true 0).mul (cR false))).div cΔ nΔ).congr fun x => ?_
    change ((F false x).x*R true x-(F true x).x*R false x)/Δ x = _
    rw [div_eq_iff (nΔ x),eq,eq]; simp only [Δ]; ring

/-- The divergence theorem for trace-free tensors, on the closure of the regular fields. -/
theorem tensor_law (v : (regularTests s).topologicalClosure) : TensorLaw (generator s).seed.disks (WeakJet.read v) where
  ibp m q cm hq change := by
    have r : RegularPart q := hq
    have h : Reads s m q := change
    obtain ⟨T,dT,t,inv⟩ := plane_tensor h r
    obtain ⟨c1,c2⟩ := tensorDiv_cont h r cm
    have re := Complex.continuous_re.comp cm
    have im := Complex.continuous_im.comp cm
    have a := closing s (fun x => ![(tensorDiv (q x)).re,(tensorDiv (q x)).im,(m x).re,(m x).im,(m x).im,-(m x).re])
      (continuous_pi fun i => by
        fin_cases i
        · exact c1
        · exact c2
        · exact re
        · exact im
        · exact im
        · exact re.neg)
      (fun V hV d => ?_) v
    · refine ⟨a.1.congr (.of_forall fun x => ?_),Eq.trans (integral_congr_ae (.of_forall fun x => ?_)) a.2⟩ <;>
        (simp [flux_split,Fin.sum_univ_succ,pack]; ring)
    · rw [←stokes s.divergence (contract_invariant hV inv) (contract_smooth dT d.weaken)]
      refine integral_congr_ae (.of_forall fun x => ?_)
      change _ = divergence (contract T V) (place x.1 x.2.val)
      rw [contract_div h r d.weaken dT t]
      simp [flux_split,Fin.sum_univ_succ,pack]; ring

/-! ### The foundation -/

/-- Weyl's lemma for the quartic: a square integrable trace-free tensor orthogonal to the
strain of every regular vector field is holomorphic after a change on a null set. -/
def WeylLemma (s : ScalarInputs u g) : Prop :=
  ∀ t : TensorL, (∀ V, Invariant V → Smooth 2 V → (∫ x, ⟪t x,Gauge.strain (flowOf s V x)⟫ ∂μ) = 0) →
    ∃ h ∈ harmonicSpace (generator s).seed.disks, t =ᵐ[μ] h

/-- The interior regularity cited for the quartic: an eigenfunction with two continuous
derivatives has a third, and Weyl's lemma. -/
structure Regularity (s : ScalarInputs u g) : Prop where
  third : ThirdOrder s
  weyl : WeylLemma s

/-- Holomorphic tensors are continuous. -/
def asContinuous (s : ScalarInputs u g) : harmonicSpace (generator s).seed.disks →ₗ[ℝ] C(Faces,ℂ) where
  toFun h := ⟨h.val,h.property.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Holomorphic tensors as square integrable ones. -/
def holomorphicL (s : ScalarInputs u g) : harmonicSpace (generator s).seed.disks →ₗ[ℝ] TensorL :=
  (ContinuousMap.toLp 2 μ ℝ).toLinearMap.comp (asContinuous s)

theorem holomorphic_ae (h : harmonicSpace (generator s).seed.disks) : holomorphicL s h =ᵐ[μ] h.val :=
  ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) μ (asContinuous s h)

namespace Regularity
variable (c : Regularity s)
include c

theorem inside : obstruction (core s c.third).energy ≤ LinearMap.range (holomorphicL s) := by
  intro t ht
  obtain ⟨h,mem,e⟩ := c.weyl t (fun V hV d => by
    obtain ⟨w,hw,ew⟩ := regular_mem s hV d
    have z : ⟪t,WeakJet.D w⟫ = 0 := ht ⟨w,(regularTests s).le_topologicalClosure hw⟩
    rw [L2.inner_def] at z
    rw [←z]
    refine integral_congr_ae ?_
    filter_upwards [D_ae w,ew] with x h1 h2
    rw [h1,h2])
  exact ⟨⟨h,mem⟩,Lp.ext ((holomorphic_ae ⟨h,mem⟩).trans e.symm)⟩

/-- The count of holomorphic tensors is proved, so no index theorem is cited. -/
theorem count : FiniteDimensional ℝ (obstruction (core s c.third).energy) ∧ Module.finrank ℝ (obstruction (core s c.third).energy) ≤ 12 := by
  obtain ⟨f,b⟩ := CyclicCover.dimension (tiled s).plane.quartic (tiled s).plane.seams
  letI : FiniteDimensional ℝ (harmonicSpace (generator s).seed.disks) := f
  have b' : Module.finrank ℝ (harmonicSpace (generator s).seed.disks) ≤ 12 := b
  have le := c.inside
  exact ⟨Submodule.finiteDimensional_of_le le,(Submodule.finrank_mono le).trans ((LinearMap.finrank_range_le _).trans b')⟩

def foundation : Foundation s where
  core := core s c.third
  finite := c.count.1
  dimension := c.count.2
  smooth := SmoothJet s
  component := component s
  star := smooth_star s
  green v := green_law s v
  grad v := grad_law s v
  val v := val_law s v
  tensor v := tensor_law v
end Regularity

#print axioms tensor_law
#print axioms Regularity.foundation
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut.Stokes
