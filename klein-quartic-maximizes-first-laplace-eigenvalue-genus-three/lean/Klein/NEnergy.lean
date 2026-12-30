import NMeasure
import HTForm
import MWGreen
import Mathlib.Analysis.Calculus.Rademacher

/-! # The Dirichlet form of a competitor
Locally Lipschitz functions are differentiable almost everywhere. The squared
length of the gradient is computed in the plane with the inverse hyperbolic
metric, is unchanged by the group, and is integrated over a fundamental domain.
The first eigenvalue is the infimum of the Rayleigh quotient. -/
namespace Klein.Fuchs
open MeasureTheory Set Topology Filter
open scoped Pointwise ENNReal NNReal
open Primitive Primitive.Lifted Darts.Project Pants.Weave.Paving Riemann
open Spline.Axis (time)
open Spline.Deck.Patches (weight measurable_weight)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

abbrev Covector := V →L[ℝ] ℝ

/-- The inverse hyperbolic metric at `p`, in coordinates of the hyperboloid. -/
def cometric (p : V) (L M : Covector) : ℝ :=
  L (1,0)*M (1,0)+L (0,1)*M (0,1)+(p.1*L (1,0)+p.2*L (0,1))*(p.1*M (1,0)+p.2*M (0,1))

theorem cometric_symm (p : V) (L M : Covector) : cometric p L M = cometric p M L := by unfold cometric; ring
theorem cometric_nonneg (p : V) (L : Covector) : 0 ≤ cometric p L L := by
  unfold cometric
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
theorem cometric_add (p : V) (L M N : Covector) : cometric p L (M+N) = cometric p L M+cometric p L N := by
  simp only [cometric,ContinuousLinearMap.add_apply]; ring
theorem cometric_smul (p : V) (L M : Covector) (r : ℝ) : cometric p L (r • M) = r*cometric p L M := by
  simp only [cometric,ContinuousLinearMap.smul_apply,smul_eq_mul]; ring
@[simp] theorem cometric_zero (p : V) (L : Covector) : cometric p L 0 = 0 := by simp [cometric]
@[simp] theorem zero_cometric (p : V) (L : Covector) : cometric p 0 L = 0 := by simp [cometric]

theorem covector_apply (L : Covector) (v : V) : L v = v.1*L (1,0)+v.2*L (0,1) := by
  have : v = v.1 • ((1,0):V)+v.2 • ((0,1):V) := by ext <;> simp
  conv_lhs => rw [this]
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

theorem cometric_bound (p : V) (L M : Covector) : |cometric p L M| ≤ (2+(|p.1|+|p.2|)^2)*(‖L‖*‖M‖) := by
  have n1 : ‖((1,0):V)‖ = 1 := by simp [Prod.norm_def]
  have n2 : ‖((0,1):V)‖ = 1 := by simp [Prod.norm_def]
  have a (N : Covector) : |N (1,0)| ≤ ‖N‖ := by simpa [n1] using N.le_opNorm (1,0)
  have b (N : Covector) : |N (0,1)| ≤ ‖N‖ := by simpa [n2] using N.le_opNorm (0,1)
  have c (N : Covector) : |p.1*N (1,0)+p.2*N (0,1)| ≤ (|p.1|+|p.2|)*‖N‖ := by
    refine (abs_add _ _).trans ?_
    rw [abs_mul,abs_mul,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (a N) (abs_nonneg _)) (mul_le_mul_of_nonneg_left (b N) (abs_nonneg _))
  have k {x y X Y : ℝ} (h : |x| ≤ X) (g : |y| ≤ Y) : |x*y| ≤ X*Y := by
    rw [abs_mul]; exact mul_le_mul h g (abs_nonneg _) ((abs_nonneg _).trans h)
  refine (abs_add _ _).trans ((add_le_add_right (abs_add _ _) _).trans ?_)
  have := add_le_add (add_le_add (k (a L) (a M)) (k (b L) (b M))) (k (c L) (c M))
  refine this.trans (le_of_eq ?_); ring

/-- The spatial parts of the columns of a Lorentz transformation are complete. -/
theorem complete (F : Motion) (e : V) :
    (Lifted.dot e (F.L (0,1,0)).2) • (F.L (0,1,0)).2+(Lifted.dot e (F.L (0,0,1)).2) • (F.L (0,0,1)).2
      -(Lifted.dot e (F.L (1,0,0)).2) • (F.L (1,0,0)).2 = e := by
  obtain ⟨z,hz⟩ := F.L.surjective (0,e)
  have c (w : Space) : lor z w = -Lifted.dot e (F.L w).2 := by
    rw [←F.inner,hz]; simp [lor]
  have c0 := c (1,0,0)
  have c1 := c (0,1,0)
  have c2 := c (0,0,1)
  simp only [lor,Lifted.dot,mul_one,mul_zero,add_zero,sub_zero,zero_add,zero_sub] at c0 c1 c2
  have d : z = z.1 • ((1,0,0):Space)+z.2.1 • ((0,1,0):Space)+z.2.2 • ((0,0,1):Space) := by ext <;> simp
  have h := congrArg Prod.snd hz
  rw [d,map_add,map_add,map_smul,map_smul,map_smul,c0,neg_inj.mp c1,neg_inj.mp c2] at h
  simp only [Prod.snd_add,Prod.smul_snd] at h
  conv_rhs => rw [←h]
  simp only [Lifted.dot]
  module

theorem time_square (p : V) : time p^2 = 1+(p.1^2+p.2^2) := by
  rw [time,Real.sq_sqrt (by positivity)]; ring

variable {S : SurfaceGroup} {l : ℕ → ℝ} (G : Loops S l)

namespace Loops

theorem differential_apply (F : Motion) (p v : V) : differential G.chart F p v =
    ((time p)⁻¹*Lifted.dot p v) • (F.L (1,0,0)).2+v.1 • (F.L (0,1,0)).2+v.2 • (F.L (0,0,1)).2 := by
  have h : 0 < time p := (SurfaceGroup.time_upper p).2
  have s : speed p v = (time p)⁻¹*Lifted.dot p v := by
    rw [←speed_dot,inv_mul_cancel_left₀ h.ne']
  change (F.L (speed p v,v)).2 = _
  have d : ((speed p v,v):Space) = speed p v • ((1,0,0):Space)+v.1 • ((0,1,0):Space)+v.2 • ((0,0,1):Space) := by ext <;> simp
  rw [d,map_add,map_add,map_smul,map_smul,map_smul,s]; rfl

theorem shift_apply (F : Motion) (p : V) : Riemann.shift G.chart F p =
    time p • (F.L (1,0,0)).2+p.1 • (F.L (0,1,0)).2+p.2 • (F.L (0,0,1)).2 := by
  change (F.L (time p,p)).2 = _
  have d : ((time p,p):Space) = time p • ((1,0,0):Space)+p.1 • ((0,1,0):Space)+p.2 • ((0,0,1):Space) := by ext <;> simp
  rw [d,map_add,map_add,map_smul,map_smul,map_smul]; rfl

/-- A Lorentz motion preserves the inverse metric. -/
theorem cometric_move (F : Motion) (p : V) (L M : Covector) :
    cometric p (L.comp (differential G.chart F p)) (M.comp (differential G.chart F p)) =
      cometric (Riemann.shift G.chart F p) L M := by
  have h : 0 < time p := (SurfaceGroup.time_upper p).2
  have r1 : (time p)⁻¹*time p = 1 := inv_mul_cancel₀ h.ne'
  have r2 := time_square p
  have e1 := complete F (1,0)
  have e2 := complete F (0,1)
  simp only [cometric,ContinuousLinearMap.comp_apply,G.differential_apply,G.shift_apply]
  generalize (F.L (1,0,0)).2 = X at *
  generalize (F.L (0,1,0)).2 = Y at *
  generalize (F.L (0,0,1)).2 = Z at *
  have g11 := congrArg Prod.fst e1
  have g12 := congrArg Prod.snd e1
  have g22 := congrArg Prod.snd e2
  simp only [Lifted.dot,one_mul,zero_mul,add_zero,zero_add,Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at g11 g12 g22
  simp only [covector_apply L (_+_),covector_apply M (_+_)]
  simp only [Lifted.dot,mul_one,mul_zero,add_zero,zero_add,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul,one_mul,zero_mul]
  generalize (time p)⁻¹ = k at *
  generalize time p = t at *
  generalize L (1,0) = a at *
  generalize L (0,1) = b at *
  generalize M (1,0) = c at *
  generalize M (0,1) = d at *
  linear_combination ((X.1*a+X.2*b)*(X.1*c+X.2*d)*((p.1^2+p.2^2)*(k*t+1)) +
      t*((X.1*a+X.2*b)*((p.1*Y.1+p.2*Z.1)*c+(p.1*Y.2+p.2*Z.2)*d)+((p.1*Y.1+p.2*Z.1)*a+(p.1*Y.2+p.2*Z.2)*b)*(X.1*c+X.2*d)))*r1 -
    ((X.1*a+X.2*b)*(X.1*c+X.2*d)*(k^2*(p.1^2+p.2^2)+1) +
      k*((X.1*a+X.2*b)*((p.1*Y.1+p.2*Z.1)*c+(p.1*Y.2+p.2*Z.2)*d)+((p.1*Y.1+p.2*Z.1)*a+(p.1*Y.2+p.2*Z.2)*b)*(X.1*c+X.2*d)))*r2 +
    a*c*g11+(a*d+b*c)*g12+b*d*g22
end Loops

theorem Geodesics.cometric_move (G : Geodesics S l) (F : Motion) (p : V) (L M : Covector) :
    cometric p (L.comp (differential G.chart F p)) (M.comp (differential G.chart F p)) =
      cometric (Riemann.shift G.chart F p) L M := G.loops.cometric_move F p L M

/-! ### Functions on the surface -/

/-- Locally Lipschitz functions. -/
def Tame (S : SurfaceGroup) (f : S.Point → ℝ) : Prop := LocallyLipschitz (f ∘ S.project)

def grad (S : SurfaceGroup) (f : S.Point → ℝ) (p : V) : Covector := fderiv ℝ (f ∘ S.project) p

/-- The inner product of two gradients. -/
def density (S : SurfaceGroup) (f g : S.Point → ℝ) (p : V) : ℝ := cometric p (grad S f p) (grad S g p)

include G in
theorem density_move (f g : S.Point → ℝ) (γ : S.Δ) (p : V) : density S f g (γ • p) = density S f g p := by
  have inv (h : S.Point → ℝ) (δ : S.Δ) : (h ∘ S.project) ∘ (Riemann.shift G.chart (G.rotate δ)) = h ∘ S.project := by
    funext q
    exact congrArg h ((S.project_eq _ _).mpr ⟨δ⁻¹,inv_smul_smul δ q⟩)
  have move (h : S.Point → ℝ) (δ : S.Δ) (q : V) (d : DifferentiableAt ℝ (h ∘ S.project) (δ • q)) :
      HasFDerivAt (h ∘ S.project) ((grad S h (δ • q)).comp (differential G.chart (G.rotate δ) q)) q := by
    have := HasFDerivAt.comp q (g := h ∘ S.project) (f := Riemann.shift G.chart (G.rotate δ))
      (show HasFDerivAt (h ∘ S.project) (grad S h (δ • q)) (Riemann.shift G.chart (G.rotate δ) q) from d.hasFDerivAt)
      (deriv_shift G.chart (G.rotate δ) q)
    rwa [inv] at this
  have diff (h : S.Point → ℝ) : DifferentiableAt ℝ (h ∘ S.project) (γ • p) ↔ DifferentiableAt ℝ (h ∘ S.project) p := by
    refine ⟨fun d => (move h γ p d).differentiableAt,fun d => ?_⟩
    have := move h γ⁻¹ (γ • p) (by rwa [inv_smul_smul])
    exact this.differentiableAt
  have zero (h : S.Point → ℝ) (d : ¬DifferentiableAt ℝ (h ∘ S.project) p) :
      grad S h p = 0 ∧ grad S h (γ • p) = 0 :=
    ⟨fderiv_zero_of_not_differentiableAt d,fderiv_zero_of_not_differentiableAt (fun e => d ((diff h).mp e))⟩
  by_cases a : DifferentiableAt ℝ (f ∘ S.project) p
  · by_cases b : DifferentiableAt ℝ (g ∘ S.project) p
    · rw [density,density,G.smul_shift γ p,←G.cometric_move,←G.smul_shift γ p,←(move f γ p ((diff f).mpr a)).fderiv,←(move g γ p ((diff g).mpr b)).fderiv]; rfl
    · rw [density,density,(zero g b).1,(zero g b).2]; simp
  · rw [density,density,(zero f a).1,(zero f a).2]; simp

theorem density_measurable (f g : S.Point → ℝ) : Measurable (density S f g) := by
  have a (h : S.Point → ℝ) (v : V) : Measurable fun p => grad S h p v := measurable_fderiv_apply_const ℝ _ v
  unfold density cometric
  exact (((a f _).mul (a g _)).add ((a f _).mul (a g _))).add
    (((measurable_fst.mul (a f _)).add (measurable_snd.mul (a f _))).mul
      ((measurable_fst.mul (a g _)).add (measurable_snd.mul (a g _))))

namespace Tame
variable {f g : S.Point → ℝ}

theorem differentiable (h : Tame S f) : ∀ᵐ p ∂(volume : Measure V), DifferentiableAt ℝ (f ∘ S.project) p := by
  letI : Measure.IsAddHaarMeasure (volume : Measure V) := by
    rw [Measure.volume_eq_prod ℝ ℝ]; infer_instance
  choose K t ht hl using h
  obtain ⟨s,cs,hs⟩ := TopologicalSpace.countable_cover_nhds fun x => interior_mem_nhds.mpr (ht x)
  have k (x : V) := (hl x).ae_differentiableWithinAt_of_mem (μ := volume)
  have all := (ae_ball_iff cs).mpr fun x _ => k x
  filter_upwards [all] with p hp
  have : p ∈ ⋃ x ∈ s, interior (t x) := by rw [hs]; trivial
  obtain ⟨x,hx,m⟩ := mem_iUnion₂.mp this
  exact (hp x hx (interior_subset m)).differentiableAt (mem_interior_iff_mem_nhds.mp m)

theorem continuous (h : Tame S f) : Continuous f := by
  have q : IsQuotientMap S.project := S.project_open.isQuotientMap S.project_cont S.project_onto
  exact q.continuous_iff.mpr (LocallyLipschitz.continuous h)

theorem grad_bound (h : Tame S f) {K : Set V} (hK : IsCompact K) : ∃ C, ∀ p ∈ K, ‖grad S f p‖ ≤ C := by
  choose c t ht hl using h
  obtain ⟨s,_,hs⟩ := hK.elim_nhds_subcover (fun x => interior (t x)) fun x _ => interior_mem_nhds.mpr (ht x)
  refine ⟨∑ x ∈ s, (c x:ℝ),fun p hp => ?_⟩
  obtain ⟨x,hx,m⟩ := mem_iUnion₂.mp (hs hp)
  refine (norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp m) (hl x)).trans ?_
  exact Finset.single_le_sum (f := fun x => (c x:ℝ)) (fun x _ => (c x).coe_nonneg) hx

theorem combination (hf : Tame S f) (hg : Tame S g) (a b : ℝ) : Tame S (fun x => a*f x+b*g x) := by
  have c : ContDiff ℝ 1 (fun p : ℝ × ℝ => a*p.1+b*p.2) :=
    (contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)
  exact c.locallyLipschitz.comp (hf.prodMk hg)

theorem centered (hf : Tame S f) (t : ℝ) : Tame S (fun x => f x-t) := by
  have c : ContDiff ℝ 1 (fun p : ℝ => p-t) := contDiff_id.sub contDiff_const
  exact c.locallyLipschitz.comp hf

/-- Functions with zero product have orthogonal gradients. -/
theorem orthogonal (z : ∀ x, f x*g x = 0) {p : V} (hf : DifferentiableAt ℝ (f ∘ S.project) p)
    (hg : DifferentiableAt ℝ (g ∘ S.project) p) : grad S f p = 0 ∨ grad S g p = 0 := by
  by_contra bad
  rw [not_or] at bad
  obtain ⟨bf,bg⟩ := bad
  have z' (q : V) : (f ∘ S.project) q*(g ∘ S.project) q = 0 := z _
  unfold grad at bf bg
  generalize f ∘ S.project = u at *
  generalize g ∘ S.project = v at *
  have a : u p = 0 := by
    by_contra n
    apply bg
    have : v =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [hf.continuousAt.eventually_ne n] with q hq
      exact (mul_eq_zero.mp (z' q)).resolve_left hq
    rw [this.fderiv_eq]; exact fderiv_const_apply _
  have b : v p = 0 := by
    by_contra n
    apply bf
    have : u =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [hg.continuousAt.eventually_ne n] with q hq
      exact (mul_eq_zero.mp (z' q)).resolve_right hq
    rw [this.fderiv_eq]; exact fderiv_const_apply _
  obtain ⟨x,hx⟩ : ∃ x, fderiv ℝ u p x ≠ 0 := by
    by_contra n; push_neg at n; exact bf (ContinuousLinearMap.ext n)
  obtain ⟨y,hy⟩ : ∃ y, fderiv ℝ v p y ≠ 0 := by
    by_contra n; push_neg at n; exact bg (ContinuousLinearMap.ext n)
  obtain ⟨w,h1,h2⟩ : ∃ w, fderiv ℝ u p w ≠ 0 ∧ fderiv ℝ v p w ≠ 0 := by
    by_cases h : fderiv ℝ v p x = 0
    · by_cases k : fderiv ℝ u p y = 0
      · exact ⟨x+y,by rwa [map_add,k,add_zero],by rwa [map_add,h,zero_add]⟩
      · exact ⟨y,k,hy⟩
    · exact ⟨x,hx,h⟩
  have line : HasDerivAt (fun t : ℝ => p+t • w) w 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const w).const_add p
  have e : p+(0:ℝ) • w = p := by simp
  have d (r : V → ℝ) (hr : DifferentiableAt ℝ r p) : HasDerivAt (fun t : ℝ => r (p+t • w)) (fderiv ℝ r p w) 0 := by
    have hr' : HasFDerivAt r (fderiv ℝ r p) (p+(0:ℝ) • w) := by rw [e]; exact hr.hasFDerivAt
    exact hr'.comp_hasDerivAt 0 line
  obtain ⟨t,ht,ht'⟩ := (((d u hf).eventually_ne h1 (c := 0)).and ((d v hg).eventually_ne h2 (c := 0))).exists
  exact mul_ne_zero ht ht' (z' _)
end Tame

/-- A closed surface of genus three: the area of the quotient is `8π`. -/
structure GenusThree (S : SurfaceGroup) : Prop extends Closed S where
  total : covolume S.Δ V SurfaceGroup.skyArea = ENNReal.ofReal (8*Real.pi)

/-- Compact sets have finite hyperbolic area. -/
theorem skyArea_finite {K : Set V} (hK : IsCompact K) : SurfaceGroup.skyArea K < ⊤ := by
  letI : Measure.IsAddHaarMeasure (volume : Measure V) := by
    rw [Measure.volume_eq_prod ℝ ℝ]; infer_instance
  rw [SurfaceGroup.skyArea,withDensity_apply _ hK.measurableSet]
  refine lt_of_le_of_lt (lintegral_mono (g := fun _ => ENNReal.ofReal 1) fun p => ?_) ?_
  · unfold weight
    refine ENNReal.ofReal_le_ofReal ?_
    have d : 1+p.1^2+p.2^2 ≠ 0 := by positivity
    have e : Spline.Deck.density p = √((1+p.1^2+p.2^2)⁻¹) := by
      refine congrArg Real.sqrt ?_
      field_simp; ring
    rw [e]
    exact Real.sqrt_le_one.mpr (inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg p.1,sq_nonneg p.2]))
  · rw [lintegral_const,Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

namespace Closed
variable (h : Closed S)
include h

/-- The Dirichlet form. -/
def form (f g : S.Point → ℝ) : ℝ := ∫ p in h.cell G, density S f g p ∂SurfaceGroup.skyArea

/-- A compact surface has finite area. -/
theorem finite : IsFiniteMeasure (h.area G) := by
  haveI := h.discrete.plane
  haveI := group_countable S.Δ V
  haveI := G.area_invariant
  obtain ⟨K,hK,c⟩ := h.compact
  have hJ : IsCompact (S.plane.symm '' K) := hK.image S.plane.symm.continuous
  letI : MeasurableSpace S.Δ := ⊤
  haveI : MeasurableSMul S.Δ V :=
    { measurable_const_smul := fun γ => (continuous_const_smul γ).measurable,
      measurable_smul_const := fun _ => measurable_from_top }
  refine ⟨?_⟩
  rw [Closed.area,Measure.map_apply S.project_cont.measurable MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
  have cov : h.cell G ⊆ ⋃ γ : S.Δ, γ • (S.plane.symm '' K) ∩ h.cell G := by
    intro p hp
    obtain ⟨γ,hγ⟩ := c (S.plane p)
    refine mem_iUnion.mpr ⟨γ⁻¹,⟨γ • p,⟨_,hγ,rfl⟩,inv_smul_smul γ p⟩,hp⟩
  refine ((measure_mono cov).trans (measure_iUnion_le _)).trans_lt ?_
  rw [←(h.cell_fundamental G).measure_eq_tsum]
  exact skyArea_finite hJ

theorem finite_cell : IsFiniteMeasure (SurfaceGroup.skyArea.restrict (h.cell G)) := by
  haveI := h.finite G
  refine ⟨?_⟩
  have := measure_lt_top (h.area G) univ
  rwa [Closed.area,Measure.map_apply S.project_cont.measurable MeasurableSet.univ,preimage_univ] at this

theorem continuous_integrable {f : S.Point → ℝ} (hf : Continuous f) : Integrable f (h.area G) := by
  haveI := h.finite G
  haveI := h.compactSpace
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

include G in
theorem density_bound {f g : S.Point → ℝ} (hf : Tame S f) (hg : Tame S g) : ∃ C, ∀ p, |density S f g p| ≤ C := by
  obtain ⟨K,hK,c⟩ := h.compact
  have hJ : IsCompact (S.plane.symm '' K) := hK.image S.plane.symm.continuous
  obtain ⟨A,hA⟩ := hf.grad_bound hJ
  obtain ⟨B,hB⟩ := hg.grad_bound hJ
  obtain ⟨R,hR⟩ := hJ.exists_bound_of_continuousOn (f := fun p : V => 2+(|p.1|+|p.2|)^2) (by fun_prop)
  refine ⟨R*(A*B),fun p => ?_⟩
  obtain ⟨γ,hγ⟩ := c (S.plane p)
  have m : γ • p ∈ S.plane.symm '' K := ⟨_,hγ,rfl⟩
  rw [←density_move G f g γ p]
  refine (cometric_bound _ _ _).trans ?_
  have a := hA _ m
  have b := hB _ m
  have r := (le_abs_self _).trans (hR _ m)
  exact mul_le_mul r (mul_le_mul a b (norm_nonneg _) ((norm_nonneg _).trans a)) (by positivity)
    ((by positivity : (0:ℝ) ≤ 2+(|(γ • p).1|+|(γ • p).2|)^2).trans r)

theorem density_integrable {f g : S.Point → ℝ} (hf : Tame S f) (hg : Tame S g) :
    Integrable (density S f g) (SurfaceGroup.skyArea.restrict (h.cell G)) := by
  haveI := h.finite_cell G
  obtain ⟨C,hC⟩ := h.density_bound G hf hg
  exact ⟨(density_measurable f g).aestronglyMeasurable,hasFiniteIntegral_of_bounded (.of_forall hC)⟩

theorem almost {P : V → Prop} (hP : ∀ᵐ p ∂(volume : Measure V), P p) :
    ∀ᵐ p ∂(SurfaceGroup.skyArea.restrict (h.cell G)), P p :=
  ae_restrict_of_ae ((withDensity_absolutelyContinuous _ _).ae_le hP)

theorem grad_combination {f g : S.Point → ℝ} (a b : ℝ) {p : V} (hf : DifferentiableAt ℝ (f ∘ S.project) p)
    (hg : DifferentiableAt ℝ (g ∘ S.project) p) :
    grad S (fun x => a*f x+b*g x) p = a • grad S f p+b • grad S g p := by
  have _ := h
  exact ((hf.hasFDerivAt.const_mul a).add (hg.hasFDerivAt.const_mul b)).fderiv

theorem form_combination {e f g : S.Point → ℝ} (he : Tame S e) (hf : Tame S f) (hg : Tame S g) (a b : ℝ) :
    h.form G e (fun x => a*f x+b*g x) = a*h.form G e f+b*h.form G e g := by
  unfold form
  rw [←integral_const_mul,←integral_const_mul,←integral_add ((h.density_integrable G he hf).const_mul a)
    ((h.density_integrable G he hg).const_mul b)]
  refine integral_congr_ae ?_
  filter_upwards [h.almost G hf.differentiable,h.almost G hg.differentiable] with p u v
  rw [density,h.grad_combination a b u v,cometric_add,cometric_smul,cometric_smul]; rfl

theorem form_symm (f g : S.Point → ℝ) : h.form G f g = h.form G g f := by
  unfold form density; simp only [cometric_symm]

theorem form_disjoint {f g : S.Point → ℝ} (hf : Tame S f) (hg : Tame S g) (z : ∀ x, f x*g x = 0) : h.form G f g = 0 := by
  unfold form
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h.almost G hf.differentiable,h.almost G hg.differentiable] with p u v
  rcases Tame.orthogonal z u v with e|e <;> simp [density,e]

theorem form_nonneg (f : S.Point → ℝ) : 0 ≤ h.form G f f :=
  integral_nonneg fun _ => cometric_nonneg _ _

/-- The first eigenvalue, by the Rayleigh principle. -/
def first : ℝ := sInf {r | ∃ f, Tame S f ∧ (∫ x, f x ∂h.area G) = 0 ∧ (∫ x, (f x)^2 ∂h.area G) ≠ 0 ∧
  r = h.form G f f/∫ x, (f x)^2 ∂h.area G}

theorem gap {f : S.Point → ℝ} (hf : Tame S f) (z : (∫ x, f x ∂h.area G) = 0) :
    h.first G*(∫ x, (f x)^2 ∂h.area G) ≤ h.form G f f := by
  have p : 0 ≤ ∫ x, (f x)^2 ∂h.area G := integral_nonneg fun _ => sq_nonneg _
  by_cases n : (∫ x, (f x)^2 ∂h.area G) = 0
  · rw [n,mul_zero]; exact h.form_nonneg G f
  · refine (le_div_iff₀ (lt_of_le_of_ne p (Ne.symm n))).mp (csInf_le ⟨0,?_⟩ ⟨f,hf,z,n,rfl⟩)
    rintro _ ⟨g,_,_,_,rfl⟩
    exact div_nonneg (h.form_nonneg G g) (integral_nonneg fun _ => sq_nonneg _)

/-- The weak Laplacian of the surface. -/
def weak : Primitive.Weak (h.first G) S.Point where
  domain := Tame S
  integral f := ∫ x, f x ∂h.area G
  energy f := h.form G f f
  gap _ hf z := h.gap G hf z
  combine f g hf hg z a b := by
    have cf := hf.continuous
    have cg := hg.continuous
    have t := hf.combination hg a b
    refine ⟨t,?_,?_,?_⟩
    · change (∫ x, a*f x+b*g x ∂h.area G) = _
      rw [integral_add ((h.continuous_integrable G cf).const_mul a) ((h.continuous_integrable G cg).const_mul b),
        integral_const_mul,integral_const_mul]
    · have e (x : S.Point) : (a*f x+b*g x)^2 = a^2*(f x)^2+b^2*(g x)^2 := by linear_combination 2*a*b*z x
      change (∫ x, (a*f x+b*g x)^2 ∂h.area G) = _
      simp only [e]
      rw [integral_add ((h.continuous_integrable G (cf.pow 2)).const_mul _) ((h.continuous_integrable G (cg.pow 2)).const_mul _),
        integral_const_mul,integral_const_mul]
    · change h.form G _ _ = _
      rw [h.form_combination G t hf hg,h.form_symm G _ f,h.form_symm G _ g,h.form_combination G hf hf hg,
        h.form_combination G hg hf hg,h.form_disjoint G hf hg z,h.form_symm G g f,h.form_disjoint G hf hg z]
      ring

end Closed

namespace GenusThree
variable (h : GenusThree S)
include h

def areaForm : Spline.Area (h.weak G) where
  measurable := S.borel
  μ := h.area G
  finite := h.finite G
  area := by rw [Measure.real,h.area_real G,h.total,ENNReal.toReal_ofReal (by positivity)]
  integrate _ := rfl
  center f hf t := by
    refine ⟨hf.centered t,?_⟩
    have e : grad S (fun x => f x-t) = grad S f := funext fun p => fderiv_sub_const t
    change h.form G _ _ = h.form G _ _
    unfold Closed.form density; rw [e]
  positive f _ := h.form_nonneg G f

/-- The polarized form on the surface. -/
def pairing {G : Geodesics S l} (H : Homology G) : Spline.Deck.Patches.Window.Pairing (C := H.cycles.toFamily) (h.areaForm G.loops) where
  form := h.form G.loops
  square _ _ := rfl
  test f g hf hg := h.continuous_integrable G.loops (Tame.continuous hf |>.mul (Tame.continuous hg))
  linear f g hf hg := by
    have e : (fun x => f x+g x) = fun x => 1*f x+1*g x := by funext x; ring
    refine ⟨?_,fun k hk => ?_⟩
    · rw [e]; exact Tame.combination hf hg 1 1
    · have := h.form_combination G.loops hk hf hg 1 1
      rw [one_mul,one_mul] at this
      rw [e]; exact this
end GenusThree

#print axioms density_move
#print axioms GenusThree.areaForm
#print axioms GenusThree.pairing
end
end Klein.Fuchs
