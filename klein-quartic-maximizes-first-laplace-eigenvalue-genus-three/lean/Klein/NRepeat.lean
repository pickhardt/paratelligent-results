import NChamber
import NSpin
import WQuartic
import WRealized

/-! # The multiplicity of the low eigenvalues
The 336 symmetries relabel the chambers. If an eigenvalue has at most five
eigenfunctions, its rotations of order seven act trivially, and then so do all
rotations. On two adjacent chambers the function is the sum of one of mean zero
and one that vanishes on the common side, so its eigenvalue is at least ten. -/
namespace Klein.Repeat
open MeasureTheory Set Stability.Tiles.Triangulation Stability.Tiles.Triangulation.Standard Stability.Tiles.Triangulation.Standard.Broken
open Klein.Stability Stability.Tiles Stability.Tiles.Atlas
open scoped RealInnerProductSpace ComplexConjugate
open ComplexColumn
noncomputable section
set_option maxHeartbeats 1600000

/-! ### The inequality with the hyperbolic area -/

def pairing (p : ℝ × ℝ) : ℂ := ⟨p.1,p.2⟩

theorem area (F : ℂ → ℝ) : (∫ y : Hurwitz.sector, F y ∂faceArea) = ∫ p in Sector.S, Sector.weight p*F (pairing p) := by
  have ms := Hurwitz.sector_compact.measurableSet
  have e : hyperbolicPatch.restrict Hurwitz.sector = (volume.restrict Hurwitz.sector).withDensity fun z => ENNReal.ofReal (4/(1-‖z‖^2)^2) := by
    ext A hA
    rw [Measure.restrict_apply hA,withDensity_apply _ hA,Measure.restrict_restrict hA]
    exact euclid_area_measurable _ (hA.inter ms) fun z hz => by
      rw [_root_.Metric.mem_closedBall,dist_zero_right]; exact (Hurwitz.sector_radius hz.2).trans (by norm_num)
  have mw : Measurable fun z : ℂ => ENNReal.ofReal (4/(1-‖z‖^2)^2) := by fun_prop
  rw [show (∫ y : Hurwitz.sector, F y ∂faceArea) = ∫ z, F z ∂(hyperbolicPatch.restrict Hurwitz.sector) from
    face_preserving.integral_comp (MeasurableEmbedding.subtype_coe ms) F,e,
    integral_withDensity_eq_integral_toReal_smul mw (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have mp := Complex.volume_preserving_equiv_real_prod.symm
  rw [←mp.setIntegral_preimage_emb Complex.measurableEquivRealProd.symm.measurableEmbedding]
  refine setIntegral_congr_fun (Complex.measurableEquivRealProd.symm.measurable ms) fun p _ => ?_
  change (ENNReal.ofReal (4/(1-‖(⟨p.1,p.2⟩ : ℂ)‖^2)^2)).toReal • F (pairing p) = _
  rw [ENNReal.toReal_ofReal (by positivity),Sector.norm_pair]; rfl

def pairL : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap
theorem pairL_apply (p : ℝ × ℝ) : pairL p = pairing p := rfl

theorem gradient_sq {F : ℂ → ℝ} (C : ContDiff ℝ 1 F) (p : ℝ × ℝ) (hp : p ∈ Sector.S) :
    Sector.weight p*(rgradient F (pairing p) false^2+rgradient F (pairing p) true^2) =
      Sector.gx (F ∘ pairing) p^2+Sector.gy (F ∘ pairing) p^2 := by
  have d := C.differentiable le_rfl (pairing p)
  have k : HasFDerivAt (F ∘ pairing) ((fderiv ℝ F (pairing p)).comp pairL) p := d.hasFDerivAt.comp p pairL.hasFDerivAt
  have x : Sector.gx (F ∘ pairing) p = rpartialLine false F (pairing p) := by
    rw [Sector.gx,k.fderiv,MirrorCut.Stokes.partial_eq d]; rfl
  have y : Sector.gy (F ∘ pairing) p = rpartialLine true F (pairing p) := by
    rw [Sector.gy,k.fderiv,MirrorCut.Stokes.partial_eq d]; rfl
  have n := Sector.norm_pair p
  have r : ‖pairing p‖^2 < 1 := by have : ‖pairing p‖ < 1 := hp.1; nlinarith [norm_nonneg (pairing p)]
  change ‖pairing p‖^2 = _ at n
  rw [x,y,Sector.weight,←n]
  simp only [rgradient,factor]
  have : 1-‖pairing p‖^2 ≠ 0 := by linarith
  field_simp; ring

def mass (F : ℂ → ℝ) := ∫ y : Hurwitz.sector, F y^2 ∂faceArea
def slope (F : ℂ → ℝ) := ∫ y : Hurwitz.sector, (rgradient F y false^2+rgradient F y true^2) ∂faceArea

theorem slope_eq {F : ℂ → ℝ} (C : ContDiff ℝ 1 F) : slope F = Sector.energy (F ∘ pairing) := by
  rw [slope,area fun z => rgradient F z false^2+rgradient F z true^2]
  exact setIntegral_congr_fun Sector.S_compact.measurableSet fun p hp => gradient_sq C p hp

theorem pair_smooth {F : ℂ → ℝ} (C : ContDiff ℝ 1 F) : ContDiff ℝ 1 (F ∘ pairing) := C.comp pairL.contDiff

theorem neumann {F : ℂ → ℝ} (C : ContDiff ℝ 1 F) (m : (∫ y : Hurwitz.sector, F y ∂faceArea) = 0) : mass F ≤ slope F/10 := by
  rw [slope_eq C,mass,area fun z => F z^2]
  exact Sector.neumann (pair_smooth C) ((area F).symm.trans m)

theorem dirichlet {F : ℂ → ℝ} (C : ContDiff ℝ 1 F) (z : ∀ x : ℝ, 0 ≤ x → x < 0.4 → F x = 0) : mass F ≤ slope F/10 := by
  rw [slope_eq C,mass,area fun z => F z^2]
  exact Sector.dirichlet (pair_smooth C) z

/-- The two parts of a pair of functions. -/
theorem pair_bound {F G : ℂ → ℝ} (CF : ContDiff ℝ 1 F) (CG : ContDiff ℝ 1 G)
    (m : (∫ y : Hurwitz.sector, F y ∂faceArea)+(∫ y : Hurwitz.sector, G y ∂faceArea) = 0)
    (z : ∀ x : ℝ, 0 ≤ x → x < 0.4 → G x = F x) : mass F+mass G ≤ (slope F+slope G)/10 := by
  have ci {f : Hurwitz.sector → ℝ} (h : Continuous f) : Integrable f faceArea := h.integrable_of_hasCompactSupport (.of_compactSpace _)
  have cg {H : ℂ → ℝ} (CH : ContDiff ℝ 1 H) (b : Bool) : Continuous fun y : Hurwitz.sector => rgradient H y b := by
    have e : (fun y : ℂ => rgradient H y b) = fun y => factor y*fderiv ℝ H y (Jet.direction b) := by
      funext y; rw [rgradient,MirrorCut.Stokes.partial_eq (CH.differentiable le_rfl y)]
    have : Continuous fun y : ℂ => rgradient H y b := by
      rw [e]; exact (by unfold factor; fun_prop : Continuous factor).mul ((CH.continuous_fderiv le_rfl).clm_apply continuous_const)
    exact this.comp continuous_subtype_val
  have cF : Continuous fun y : Hurwitz.sector => F y := CF.continuous.comp continuous_subtype_val
  have cG : Continuous fun y : Hurwitz.sector => G y := CG.continuous.comp continuous_subtype_val
  have a := neumann (F:=fun z => F z+G z) (CF.add CG) ((integral_add (ci cF) (ci cG)).trans m)
  have b := dirichlet (F:=fun z => F z-G z) (CF.sub CG) fun x h0 h1 => by simp only; rw [z x h0 h1,sub_self]
  have M : mass (fun z => F z+G z)+mass (fun z => F z-G z) = 2*(mass F+mass G) := by
    simp only [mass]
    rw [←integral_add (ci ((cF.add cG).pow 2)) (ci ((cF.sub cG).pow 2)),←integral_add (ci (cF.pow 2)) (ci (cG.pow 2)),←integral_const_mul]
    exact integral_congr_ae (.of_forall fun y => by simp only; ring)
  have ga (y : ℂ) (b : Bool) : rgradient (fun z => F z+G z) y b = rgradient F y b+rgradient G y b := by
    have dF := CF.differentiable le_rfl y; have dG := CG.differentiable le_rfl y
    simp only [rgradient]; rw [MirrorCut.Stokes.partial_eq (dF.add dG),MirrorCut.Stokes.partial_eq dF,MirrorCut.Stokes.partial_eq dG,fderiv_add dF dG]
    simp only [ContinuousLinearMap.add_apply]; ring
  have gs (y : ℂ) (b : Bool) : rgradient (fun z => F z-G z) y b = rgradient F y b-rgradient G y b := by
    have dF := CF.differentiable le_rfl y; have dG := CG.differentiable le_rfl y
    simp only [rgradient]; rw [MirrorCut.Stokes.partial_eq (dF.sub dG),MirrorCut.Stokes.partial_eq dF,MirrorCut.Stokes.partial_eq dG,fderiv_sub dF dG]
    simp only [ContinuousLinearMap.sub_apply]; ring
  have E : slope (fun z => F z+G z)+slope (fun z => F z-G z) = 2*(slope F+slope G) := by
    have f0 := cg CF false; have f1 := cg CF true; have g0 := cg CG false; have g1 := cg CG true
    simp only [slope,ga,gs]
    rw [←integral_add (ci (((f0.add g0).pow 2).add ((f1.add g1).pow 2))) (ci (((f0.sub g0).pow 2).add ((f1.sub g1).pow 2))),
      ←integral_add (ci ((f0.pow 2).add (f1.pow 2))) (ci ((g0.pow 2).add (g1.pow 2))),←integral_const_mul]
    exact integral_congr_ae (.of_forall fun y => by simp only; ring)
  linarith

/-! ### The relabelling -/

def lam (s : Wall) : Equiv.Perm Face := reflect true s

theorem commute : ∀ (a b : Wall) (i : Face), lam a (reflect false b i) = reflect false b (lam a i) := by decide +kernel

structure Mode (P : RealField) (e : ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ 2 (P i)
  across : ∀ (i : Face) (s : Wall) (z : ℂ), ‖z‖ < 0.4 → ‖Glass.change s z‖ < 0.4 → P (reflect false s i) z = P i (Glass.change s z)
  equation : ∀ (i : Face) (z : ℂ), z ∈ Hurwitz.sector → lapAt (P i) z = e*P i z

theorem Mode.turn {P : RealField} {e : ℝ} (m : Mode P e) (a : Wall) : Mode (fun i => P (lam a i)) e :=
  ⟨fun i => m.smooth _,fun i s z h k => by simp only [commute]; exact m.across _ s z h k,fun i => m.equation _⟩

theorem Mode.jet {P : RealField} {e : ℝ} (m : Mode P e) :
    ∃ w : D, HasJet P w.val ∧ Matches w.val ∧ delta w.val = e • includeL w := by
  obtain ⟨w,j⟩ := smooth_jet P m.smooth
  refine ⟨w,j,match_jet P m.smooth m.across w j,?_⟩
  let xx := w.val.2.2.1 false false
  let yy := w.val.2.2.1 true true
  change -xx-yy = e • w.val.1
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (-xx) yy,Lp.coeFn_neg xx,Lp.coeFn_smul e w.val.1,
    j.second false false,j.second true true,j.value] with x sub neg smul hxx hyy hv
  rw [sub,smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,neg,Pi.neg_apply]
  change -w.val.2.2.1 false false x-w.val.2.2.1 true true x = _
  rw [hxx,hyy,lapAt_trace,m.equation _ _ x.2.property,hv]

def shuffle (σ : Equiv.Perm Face) (x : Faces) : Faces := (σ x.1,x.2)
theorem shuffle_measure (σ : Equiv.Perm Face) : MeasurePreserving (shuffle σ) μ μ := chamber.iso σ
def U (σ : Equiv.Perm Face) : Bulk →ₗᵢ[ℝ] Bulk := Lp.compMeasurePreservingₗᵢ ℝ (shuffle σ) (shuffle_measure σ)
theorem U_ae (σ : Equiv.Perm Face) (f : Bulk) : ∀ᵐ x ∂μ, U σ f x = f (shuffle σ x) := Lp.coeFn_compMeasurePreserving f (shuffle_measure σ)
theorem U_mul (σ τ : Equiv.Perm Face) (f : Bulk) : U σ (U τ f) = U (τ*σ) f := by
  apply Lp.ext
  filter_upwards [U_ae σ (U τ f),(shuffle_measure σ).quasiMeasurePreserving.ae (U_ae τ f),U_ae (τ*σ) f] with x a b c
  rw [a,b,c]; rfl
theorem U_one (f : Bulk) : U 1 f = f := by
  apply Lp.ext; filter_upwards [U_ae 1 f] with x a; rw [a]; rfl

def word (l : List Wall) : Equiv.Perm Face := (l.map lam).prod
def path : List Wall := [1,2,0,1,0,1,0,1,2,0,1,0,2]

theorem square : ∀ a : Wall, lam a*lam a = 1 := by decide +kernel
theorem order_seven : (lam 0*lam 1)^7 = 1 := by decide +kernel
theorem order_three : (lam 0*lam 2)^3 = 1 := by decide +kernel
theorem order_two : (lam 1*lam 2)^2 = 1 := by decide +kernel
theorem conjugate : word path*(lam 0*lam 1)*word path.reverse = (lam 0*lam 1)^3 := by decide +kernel
theorem inverse : word path*word path.reverse = 1 ∧ word path.reverse*word path = 1 := by decide +kernel

section
variable {V : Submodule ℝ Bulk} (stable : ∀ a, ∀ f ∈ V, U (lam a) f ∈ V)
include stable

theorem word_stable (l : List Wall) : ∀ f ∈ V, U (word l) f ∈ V := by
  induction l with
  | nil => intro f hf; change U 1 f ∈ V; rwa [U_one]
  | cons a l ih =>
    intro f hf
    have : U (word l) (U (lam a) f) = U (word (a::l)) f := U_mul _ _ _
    rw [←this]; exact ih _ (stable a f hf)

/-- On a small space all three reflections act in the same way. -/
theorem trivial_pairs [FiniteDimensional ℝ V] (d : Module.finrank ℝ V < 6) (a b : Wall) {f : Bulk} (hf : f ∈ V) :
    U (lam a*lam b) f = f := by
  let R (l : List Wall) : Module.End ℝ V := (U (word l)).toLinearMap.restrict (word_stable stable l)
  have val (l : List Wall) (x : V) : (R l x).val = U (word l) x.val := rfl
  have w01 : word [0,1] = lam 0*lam 1 := by simp [word]
  have key := Spin.rigid (R [0,1]) (R path.reverse) (R path)
    (by
      apply LinearMap.ext; intro x; apply Subtype.ext
      simp only [pow_succ,pow_zero,one_mul,Module.End.mul_apply,val,U_mul]
      rw [w01,show (lam 0*lam 1)*(lam 0*lam 1)*(lam 0*lam 1)*(lam 0*lam 1)*(lam 0*lam 1)*(lam 0*lam 1)*(lam 0*lam 1) = (lam 0*lam 1)^7 by
        simp only [pow_succ,pow_zero,one_mul,mul_assoc],order_seven,U_one]; rfl)
    (by apply LinearMap.ext; intro x; apply Subtype.ext; simp only [Module.End.mul_apply,val,U_mul]; rw [inverse.1,U_one]; rfl)
    (by apply LinearMap.ext; intro x; apply Subtype.ext; simp only [Module.End.mul_apply,val,U_mul]; rw [inverse.2,U_one]; rfl)
    (by
      apply LinearMap.ext; intro x; apply Subtype.ext
      simp only [pow_succ,pow_zero,one_mul,Module.End.mul_apply,val,U_mul]
      rw [w01,conjugate]; simp only [pow_succ,pow_zero,one_mul,mul_assoc]) d
  have seven {f : Bulk} (hf : f ∈ V) : U (lam 1) (U (lam 0) f) = f := by
    rw [U_mul,←w01]; exact congrArg Subtype.val (LinearMap.congr_fun key ⟨f,hf⟩)
  have twice (a : Wall) (f : Bulk) : U (lam a) (U (lam a) f) = f := by rw [U_mul,square,U_one]
  have e01 {f : Bulk} (hf : f ∈ V) : U (lam 0) f = U (lam 1) f := by
    rw [←twice 1 (U (lam 0) f),seven hf]
  have e02 {f : Bulk} (hf : f ∈ V) : U (lam 0) f = U (lam 2) f := by
    let A (f : Bulk) := U (lam 2) (U (lam 0) f)
    have hA {f : Bulk} (hf : f ∈ V) : A f ∈ V := stable _ _ (stable _ _ hf)
    have a3 (f : Bulk) : A (A (A f)) = f := by
      simp only [A,U_mul]
      rw [show lam 0*lam 2*(lam 0*lam 2)*(lam 0*lam 2) = (lam 0*lam 2)^3 by simp only [pow_succ,pow_zero,one_mul,mul_assoc],order_three,U_one]
    have a2 {f : Bulk} (hf : f ∈ V) : A (A f) = f := by
      have : A (A f) = U (lam 2) (U (lam 1) (U (lam 2) (U (lam 1) f))) := by simp only [A]; rw [e01 hf,e01 (stable _ _ (stable _ _ hf))]
      rw [this,U_mul (lam 2) (lam 1) f,U_mul (lam 2) (lam 1),U_mul,←sq,order_two,U_one]
    have a1 : A f = f := by have := a3 f; rwa [a2 (hA hf)] at this
    rw [←twice 2 (U (lam 0) f)]; exact congrArg _ a1
  have same (a : Wall) {f : Bulk} (hf : f ∈ V) : U (lam a) f = U (lam 0) f := by
    fin_cases a
    · rfl
    · exact (e01 hf).symm
    · exact (e02 hf).symm
  rw [←U_mul,same a hf,←same b hf,twice]
end

/-! ### Labels of the same colour -/

def go (l : List (Wall × Wall)) (i : Face) : Face := l.foldl (fun j p => lam p.1 (lam p.2 j)) i
def steps : List (Wall × Wall) := [(0,1),(1,0),(0,2),(2,0),(1,2)]
def grow (n : ℕ) : List (List (Wall × Wall)) :=
  (List.range n).foldl (fun (acc : List (List (Wall × Wall)) ) _ =>
    acc ++ (acc.flatMap fun l => steps.map fun p => l++[p]).foldl (fun new l =>
      if (acc.map (go · 0)).contains (go l 0) || (new.map (go · 0)).contains (go l 0) then new else new++[l]) []) [[]]
/-- Words of even length that reach every label. -/
def table : List (List (Wall × Wall)) := grow 8
theorem reached : ∀ i : Face, (table.any fun l => go l 0 == i || go l (reflect false 1 0) == i) = true := by decide +kernel

theorem go_mean {q : Face → ℝ} (h : ∀ a b i, q (lam a (lam b i)) = q i) (l : List (Wall × Wall)) (i : Face) : q (go l i) = q i := by
  induction l generalizing i with
  | nil => rfl
  | cons p l ih => simp only [go,List.foldl_cons] at ih ⊢; rw [ih,h]
theorem go_commute (l : List (Wall × Wall)) (i : Face) : reflect false 1 (go l i) = go l (reflect false 1 i) := by
  induction l generalizing i with
  | nil => rfl
  | cons p l ih =>
    simp only [go,List.foldl_cons] at ih ⊢
    rw [ih,commute,commute]

theorem balanced {q : Face → ℝ} (h : ∀ a b i, q (lam a (lam b i)) = q i) (z : ∑ i, q i = 0) (i : Face) : q i+q (reflect false 1 i) = 0 := by
  have con (i : Face) : q i+q (reflect false 1 i) = q 0+q (reflect false 1 0) := by
    obtain ⟨l,-,e⟩ := List.any_eq_true.mp (reached i)
    rcases Bool.or_eq_true_iff.mp e with e|e
    · rw [←eq_of_beq e,go_commute,go_mean h,go_mean h]
    · rw [←eq_of_beq e,go_commute,go_mean h,go_mean h,reflect_twice,add_comm]
  have s : ∑ i, (q i+q (reflect false 1 i)) = 0 := by rw [Finset.sum_add_distrib,Equiv.sum_comp (reflect false 1) q,z,add_zero]
  simp only [con] at s
  rw [Finset.sum_const,smul_eq_zero] at s
  rw [con]; exact s.resolve_left (by simp)

/-! ### The eigenspaces -/
section
variable (L : Laws)

theorem count_all {p : Face → Prop} (h : ∀ᵐ i ∂(Measure.count : Measure Face), p i) (i : Face) : p i := by
  have := ae_iff.mp h
  rw [Measure.count_eq_zero_iff] at this
  by_contra c
  exact (Set.eq_empty_iff_forall_not_mem.mp this) i c

theorem face_sum {f : Faces → ℝ} (hf : Integrable f μ) : (∫ x, f x ∂μ) = ∑ i, ∫ y, f (i,y) ∂faceArea := by
  rw [μ,integral_prod _ hf,integral_count]

include L in
theorem symm {z w : D} (mz : Matches z.val) (mw : Matches w.val) : ⟪delta z.val,includeL w⟫ = ⟪delta w.val,includeL z⟫ := by
  have a := L.parts z w; have b := L.parts w z
  unfold Green at a b
  rw [mz true,mw false] at a; rw [mw true,mz false] at b
  rw [real_inner_comm (grad false w.val),real_inner_comm (grad true w.val)] at a
  change ⟪delta z.val,valL w.val⟫ = ⟪delta w.val,valL z.val⟫
  linarith

include L in
theorem dirichlet_form {w : D} (m : Matches w.val) {e : ℝ} (h : delta w.val = e • includeL w) :
    ‖grad false w.val‖^2+‖grad true w.val‖^2 = e*‖includeL w‖^2 := by
  have a := L.parts w w
  unfold Green at a
  rw [m true,m false,h] at a
  change _ = ⟪e • includeL w,includeL w⟫+_-_ at a
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at a
  linarith

theorem norm_faces (f : Bulk) (g : Face → ℂ → ℝ) (h : ∀ᵐ x ∂μ, f x = g x.1 x.2.val) :
    ‖f‖^2 = ∑ i, ∫ y : Hurwitz.sector, g i y^2 ∂faceArea ∧ ∀ i, Integrable (fun y : Hurwitz.sector => g i y^2) faceArea := by
  have i : Integrable (fun x : Faces => g x.1 x.2.val^2) μ := (L2.integrable_inner (𝕜:=ℝ) f f).congr (by
    filter_upwards [h] with x hx; rw [hx]; exact (sq _).symm)
  constructor
  · rw [←face_sum i,←real_inner_self_eq_norm_sq,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx; rw [hx]; exact (sq _).symm
  · intro j
    have := (integrable_prod_iff i.aestronglyMeasurable).mp i |>.1
    exact (count_all this) j

variable (b : HilbertBasis ℕ ℝ Bulk) {ev : ℕ → ℝ} {P : ℕ → RealField} (M : ∀ n, Mode (P n) (ev n))
  (val : ∀ n, ∀ᵐ x ∂μ, b n x = P n x.1 x.2.val)

theorem jet_value {Q : RealField} {w : D} (j : HasJet Q w.val) {f : Bulk} (h : ∀ᵐ x ∂μ, f x = Q x.1 x.2.val) : includeL w = f := by
  apply Lp.ext; filter_upwards [j.value,h] with x a c; exact a.trans c.symm

include L M val in
theorem moved (n m : ℕ) (a : Wall) (ne : ev n ≠ ev m) : ⟪b n,U (lam a) (b m)⟫ = 0 := by
  obtain ⟨w,j,mw,dw⟩ := (M n).jet
  obtain ⟨z,k,mz,dz⟩ := ((M m).turn a).jet
  have ew := jet_value j (val n)
  have ez : includeL z = U (lam a) (b m) := jet_value k (by
    filter_upwards [U_ae (lam a) (b m),(shuffle_measure (lam a)).quasiMeasurePreserving.ae (val m)] with x p q
    rw [p,q]; rfl)
  have s := symm L mw mz
  rw [dw,dz,real_inner_smul_left,real_inner_smul_left,ew,ez,real_inner_comm (b n)] at s
  exact (mul_eq_zero.mp (by linarith : (ev n-ev m)*⟪b n,U (lam a) (b m)⟫ = 0)).resolve_left (sub_ne_zero.mpr ne)

theorem in_span (s : Finset ℕ) (f : Bulk) (h : ∀ n ∉ s, ⟪b n,f⟫ = 0) : f ∈ Submodule.span ℝ (b '' s) := by
  have hs := b.hasSum_repr f
  have e : f = ∑ n ∈ s, b.repr f n • b n := hs.unique (hasSum_sum_of_ne_finset_zero fun n hn => by rw [b.repr_apply_apply,h n hn,zero_smul])
  rw [e]
  exact Submodule.sum_mem _ fun n hn => Submodule.smul_mem _ _ (Submodule.subset_span ⟨n,hn,rfl⟩)

include L M val in
/-- Each eigenvalue in the window has at least six eigenfunctions. -/
theorem six (n : ℕ) (pos : 0 < ev n) (low : ev n < 10) : ∃ s : Finset ℕ, 6 ≤ s.card ∧ ∀ i ∈ s, ev i = ev n := by
  classical
  by_cases fin : {i | ev i = ev n}.Finite
  swap
  · obtain ⟨t,ht,c⟩ := Set.Infinite.exists_subset_card_eq fin 6
    exact ⟨t,c.ge,fun i hi => ht hi⟩
  let s := fin.toFinset
  have hs (i : ℕ) : i ∈ s ↔ ev i = ev n := fin.mem_toFinset
  refine ⟨s,?_,fun i hi => (hs i).mp hi⟩
  refine le_of_not_gt fun small => ?_
  let V := Submodule.span ℝ (b '' (s : Set ℕ))
  have fs : (b '' (s : Set ℕ)).Finite := s.finite_toSet.image b
  haveI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ fs
  have d : Module.finrank ℝ V < 6 := by
    have e : (b '' (s : Set ℕ)) = ((s.image b : Finset Bulk) : Set Bulk) := by simp
    have : Module.finrank ℝ V ≤ (s.image b).card := by change Module.finrank ℝ (Submodule.span ℝ (b '' (s : Set ℕ))) ≤ _; rw [e]; exact finrank_span_finset_le_card _
    exact (this.trans Finset.card_image_le).trans_lt small
  have stable (a : Wall) (f : Bulk) (hf : f ∈ V) : U (lam a) f ∈ V := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨m,hm,rfl⟩
      refine in_span b s _ fun i hi => moved L b M val i m a fun e => hi ((hs i).mpr (e.trans ((hs m).mp hm)))
    · rw [map_zero]; exact V.zero_mem
    · intro x y _ _ hx hy; rw [map_add]; exact V.add_mem hx hy
    · intro c x _ hx; rw [map_smul]; exact V.smul_mem c hx
  have mem : b n ∈ V := Submodule.subset_span ⟨n,(hs n).mpr rfl,rfl⟩
  -- the means over the chambers
  let q (i : Face) := ∫ y : Hurwitz.sector, P n i y ∂faceArea
  have inv (a c : Wall) (i : Face) : q (lam a (lam c i)) = q i := by
    have t := trivial_pairs stable d a c mem
    have h : ∀ᵐ x ∂μ, P n (lam a (lam c x.1)) x.2.val = P n x.1 x.2.val := by
      filter_upwards [U_ae (lam a*lam c) (b n),(shuffle_measure (lam a*lam c)).quasiMeasurePreserving.ae (val n),val n] with x p r v
      rw [t,v,r] at p; exact p.symm
    have h' := count_all (Measure.ae_ae_of_ae_prod h) i
    exact integral_congr_ae h'
  obtain ⟨w,j,mw,dw⟩ := (M n).jet
  have ew := jet_value j (val n)
  have total : ∑ i, q i = 0 := by
    have one : Mode (fun _ _ => 1) 0 := ⟨fun _ => contDiff_const,fun _ _ _ _ _ => rfl,fun i z _ => by
      simp [lapAt,rpartialLine]⟩
    obtain ⟨z,k,mz,dz⟩ := one.jet
    have s := symm L mw mz
    rw [dw,dz,zero_smul,inner_zero_left,real_inner_smul_left,ew] at s
    have s := (mul_eq_zero.mp s).resolve_left pos.ne'
    rw [L2.inner_def] at s
    have e : (fun x => ⟪b n x,includeL z x⟫) =ᵐ[μ] fun x => P n x.1 x.2.val := by
      filter_upwards [val n,k.value] with x p r
      change includeL z x*b n x = _
      rw [p]; change valL z.val x*_ = _
      rw [show valL z.val x = 1 from r,one_mul]
    rw [integral_congr_ae e,face_sum ((L2.integrable_inner (𝕜:=ℝ) (b n) (includeL z)).congr e)] at s
    exact s
  have bal := balanced inv total
  have C (i : Face) : ContDiff ℝ 1 (P n i) := ((M n).smooth i).of_le (by norm_num)
  have each (i : Face) := pair_bound (C i) (C (reflect false 1 i)) (bal i) fun x x0 x1 => by
    have c : Glass.change 1 (x:ℂ) = x := by simp [Glass.change,ray,u]
    have r : ‖(x:ℂ)‖ < 0.4 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg x0]; exact x1
    rw [(M n).across i 1 x r (by rw [c]; exact r),c]
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => each i
  rw [Finset.sum_add_distrib,←Finset.sum_div,Finset.sum_add_distrib,Equiv.sum_comp (reflect false 1) (fun i => mass (P n i)),
    Equiv.sum_comp (reflect false 1) (fun i => slope (P n i))] at sum
  have m1 : ∑ i, mass (P n i) = 1 := by
    have := (norm_faces (b n) (P n) (val n)).1
    rw [b.orthonormal.1 n,one_pow] at this; exact this.symm
  have m2 : ∑ i, slope (P n i) = ev n := by
    have f := norm_faces (grad false w.val) (fun i z => rgradient (P n i) z false) (j.first false)
    have g := norm_faces (grad true w.val) (fun i z => rgradient (P n i) z true) (j.first true)
    have h := dirichlet_form L mw dw
    rw [ew,b.orthonormal.1 n,one_pow,mul_one,f.1,g.1,←Finset.sum_add_distrib] at h
    rw [←h]
    exact Finset.sum_congr rfl fun i _ => integral_add (f.2 i) (g.2 i)
  rw [m1,m2] at sum; linarith

#print axioms six
end
end
end Klein.Repeat
