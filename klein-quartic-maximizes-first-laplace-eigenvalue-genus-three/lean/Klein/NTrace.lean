import NDeform

/-! # Traces of the potential on the parallels of a curve
On either side of a curve the average of Z over the parallels satisfies the
weak equation used in the collar estimate. This is integration by parts in
the distance r, for a Lipschitz function. -/
namespace Klein.Core.Cylinder
open MeasureTheory Real Finset Set Source
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 35000
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {μ : Measure Ω} {L : ℝ}

open Filter Topology in
/-- The fundamental theorem of calculus for a function that is Lipschitz on an interval. -/
theorem lipschitz_integral {g g' : ℝ → ℝ} {a b K : ℝ} (h : a ≤ b) (c : Continuous g)
    (lip : ∀ x ∈ Icc a (b+1), ∀ y ∈ Icc a (b+1), |g x-g y| ≤ K*|x-y|)
    (d : ∀ᵐ x ∂volume.restrict (Icc a b), HasDerivAt g (g' x) x) : (∫ x in Icc a b, g' x) = g b-g a := by
  let h' : ℕ → ℝ := fun n => 1/((n:ℝ)+1)
  have hp (n) : 0 < h' n := by positivity
  have h1 (n) : h' n ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h0 : Tendsto h' atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,Eventually.of_forall fun n => (hp n).ne'⟩
  let F : ℕ → ℝ → ℝ := fun n x => (h' n)⁻¹*(g (x+h' n)-g x)
  have lim : Tendsto (fun n => ∫ x in Icc a b, F n x) atTop (𝓝 (∫ x in Icc a b, g' x)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => K) (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
    · exact (by fun_prop : Continuous (F n)).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Icc fun x hx => ?_
      have l := lip (x+h' n) ⟨by linarith [hx.1,hp n],by linarith [hx.2,h1 n]⟩ x ⟨hx.1,by linarith [hx.2]⟩
      rw [add_sub_cancel_left,abs_of_pos (hp n)] at l
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr (hp n)),inv_mul_le_iff₀ (hp n),mul_comm]
      exact l
    · filter_upwards [d] with x hx
      have t := (hasDerivAt_iff_tendsto_slope_zero.mp hx).comp h0
      simpa [F,Function.comp_def] using t
  have ends (n) : (∫ x in Icc a b, F n x) = (h' n)⁻¹*((∫ x in b..(b+h' n), g x)-∫ x in a..(a+h' n), g x) := by
    have i (x y : ℝ) : IntervalIntegrable g volume x y := c.intervalIntegrable x y
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le h]
    simp only [F]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub ((by fun_prop : Continuous fun x => g (x+h' n)).intervalIntegrable _ _) (i _ _),
      intervalIntegral.integral_comp_add_right]
    congr 1
    have e1 := intervalIntegral.integral_add_adjacent_intervals (i a (a+h' n)) (i (a+h' n) (b+h' n))
    have e2 := intervalIntegral.integral_add_adjacent_intervals (i a b) (i b (b+h' n))
    linarith only [e1,e2]
  have pt (x : ℝ) : Tendsto (fun n => (h' n)⁻¹*∫ y in x..(x+h' n), g y) atTop (𝓝 (g x)) := by
    have k := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable x x) (c.stronglyMeasurableAtFilter _ _) c.continuousAt
    have t := (hasDerivAt_iff_tendsto_slope_zero.mp k).comp h0
    simpa [Function.comp_def] using t
  refine tendsto_nhds_unique lim ?_
  simp only [ends,mul_sub]
  exact (pt b).sub (pt a)

/-- The derivative of Z along the normals of the curve on the side σ, where Z is
Lipschitz. It exists almost everywhere, and is bounded by the gradient. -/
structure Slope (u : Lift L μ) (Z : Ω → ℝ) (dZ : Ω → ℂ) (σ : ℝ) where
  d : ℝ → ℝ → ℝ
  measurable : Measurable (Function.uncurry d)
  bounded : ∃ B, ∀ r s, |d r s| ≤ B
  lipschitz : ∃ K, 0 ≤ K ∧ ∀ s r r', |Z (u.proj (point s (σ*r)))-Z (u.proj (point s (σ*r')))| ≤ K*|r-r'|
  deriv : ∀ s, ∀ᵐ r, HasDerivAt (fun r => Z (u.proj (point s (σ*r)))) (d r s) r
  gradient : ∀ᵐ r, ∀ᵐ s ∂arc L, |d r s| ≤ ‖dZ (u.proj (point s (σ*r)))‖

theorem point_joint : Continuous (fun p : ℝ × ℝ => point p.1 p.2) := by
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  have e : ((↑) : UpperHalfPlane → ℂ) ∘ (fun p : ℝ × ℝ => point p.1 p.2) =
      fun p : ℝ × ℝ => Complex.I*Complex.exp
        (starRingEnd ℂ (p.1+Strip.Holomorphic.height p.2*Complex.I)) :=
    funext fun p => point_flat p.1 p.2
  have h : Continuous Strip.Holomorphic.height := Real.continuous_arctan.comp Real.continuous_sinh
  rw [e]
  exact continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_conj.comp (by fun_prop)))

attribute [local irreducible] point

theorem point_away (σ : ℝ) : Continuous (fun p : ℝ × ℝ => point p.2 (σ*p.1)) := by
  have h : Continuous (fun p : ℝ × ℝ => (p.2,σ*p.1)) := by fun_prop
  have k := point_joint.comp h
  simpa only [Function.comp_def] using k

theorem point_slice (r : ℝ) : Continuous (fun s : ℝ => point s r) := by
  have h : Continuous (fun s : ℝ => (s,r)) := by fun_prop
  have k := point_joint.comp h
  simpa only [Function.comp_def] using k

namespace Slope
variable {u : Lift L μ} {Z : Ω → ℝ} {dZ : Ω → ℂ} {σ : ℝ} (a : Slope u Z dZ σ)

instance : IsFiniteMeasure (arc L) := by unfold arc; infer_instance

theorem bounded_integrable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {f : X → ℝ} (m : Measurable f) {B : ℝ} (h : ∀ x, |f x| ≤ B) : Integrable f ν :=
  (integrable_const B).mono' m.aestronglyMeasurable (Filter.Eventually.of_forall h)

omit [BorelSpace Ω] in
include a in
theorem trace_law (hw : 0 ≤ w) (cp : Continuous u.proj) (cZ : Continuous Z) (φ ψ : ℝ → ℝ)
    (cφ : Continuous φ) (cψ : Continuous ψ) (dφ : ∀ r, HasDerivAt φ (ψ r) r) (φw : φ w = 0) :
    let J := fun r => -(ψ r * (∫ s, Z (u.proj (point s (σ*r))) ∂arc L) + φ r * (∫ s, a.d r s ∂arc L))
    IntegrableOn J (Icc 0 w) ∧
      (∫ r in Icc 0 w, J r) = φ 0*(∫ s, Z (u.proj (point s 0)) ∂arc L) := by
  intro J
  let z := fun r s => Z (u.proj (point s (σ*r)))
  have cz : Continuous (Function.uncurry z) :=
    cZ.comp (cp.comp (point_away σ))
  obtain ⟨A,hA⟩ := isCompact_univ.exists_bound_of_continuousOn cZ.continuousOn
  obtain ⟨B,hB⟩ := a.bounded
  obtain ⟨P,hP⟩ := (isCompact_Icc (a := (0:ℝ)) (b := w)).exists_bound_of_continuousOn cφ.continuousOn
  obtain ⟨Q,hQ⟩ := (isCompact_Icc (a := (0:ℝ)) (b := w)).exists_bound_of_continuousOn cψ.continuousOn
  let F := fun p : ℝ × ℝ => -(ψ p.1*z p.1 p.2+φ p.1*a.d p.1 p.2)
  have mF : Measurable F := (((cψ.measurable.comp measurable_fst).mul cz.measurable).add
    ((cφ.measurable.comp measurable_fst).mul a.measurable)).neg
  have iF : Integrable F ((volume.restrict (Icc 0 w)).prod (arc L)) := by
    refine (integrable_const (Q*A+P*B)).mono' mF.aestronglyMeasurable ?_
    have hr : ∀ᵐ p ∂((volume.restrict (Icc (0:ℝ) w)).prod (arc L)), p.1 ∈ Icc (0:ℝ) w :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
    filter_upwards [hr] with p hp
    have q := hQ _ hp
    have k := hP _ hp
    have l := hA (u.proj (point p.2 (σ*p.1))) (mem_univ _)
    rw [Real.norm_eq_abs] at q k l ⊢
    change |-(ψ p.1*z p.1 p.2+φ p.1*a.d p.1 p.2)| ≤ _
    rw [abs_neg]
    refine (abs_add _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul q l (abs_nonneg _) ((abs_nonneg _).trans q)
    · rw [abs_mul]; exact mul_le_mul k (hB _ _) (abs_nonneg _) ((abs_nonneg _).trans k)
  have slice (r : ℝ) : (∫ s, F (r,s) ∂arc L) = J r := by
    have i₁ : Integrable (fun s => z r s) (arc L) :=
      bounded_integrable (cz.comp (Continuous.prodMk_right r)).measurable (fun s => hA _ (mem_univ _))
    have i₂ : Integrable (fun s => a.d r s) (arc L) :=
      bounded_integrable (a.measurable.comp measurable_prodMk_left) (hB r)
    change (∫ s, -(ψ r*z r s+φ r*a.d r s) ∂arc L) = _
    rw [integral_neg,integral_add (i₁.const_mul _) (i₂.const_mul _),integral_const_mul,integral_const_mul]
  have line (s : ℝ) : (∫ r in Icc 0 w, F (r,s)) = φ 0*Z (u.proj (point s 0)) := by
    have czs : Continuous (fun r => z r s) := cz.comp (Continuous.prodMk_left s)
    obtain ⟨K,hK,lz⟩ := a.lipschitz
    obtain ⟨P',hP'⟩ := (isCompact_Icc (a := (0:ℝ)) (b := w+1)).exists_bound_of_continuousOn cφ.continuousOn
    obtain ⟨Q',hQ'⟩ := (isCompact_Icc (a := (0:ℝ)) (b := w+1)).exists_bound_of_continuousOn cψ.continuousOn
    have f := lipschitz_integral (g := fun r => φ r*z r s) (g' := fun r => ψ r*z r s+φ r*a.d r s) (K := Q'*A+P'*K) hw
      (cφ.mul czs) (fun x hx y hy => by
        have l1 := (convex_Icc (0:ℝ) (w+1)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun r _ => (dφ r).hasDerivWithinAt) hQ' hy hx
        have l2 := lz s x y
        have l3 := hP' y hy
        have l4 := hA (u.proj (point s (σ*x))) (mem_univ _)
        rw [Real.norm_eq_abs] at l1 l3 l4
        rw [Real.norm_eq_abs] at l1
        have e : φ x*z x s-φ y*z y s = (φ x-φ y)*z x s+φ y*(z x s-z y s) := by ring
        change |φ x*z x s-φ y*z y s| ≤ _
        rw [e]
        refine (abs_add _ _).trans ?_
        rw [abs_mul,abs_mul]
        have m1 := mul_le_mul l1 l4 (abs_nonneg _) ((abs_nonneg _).trans l1)
        have m2 := mul_le_mul l3 l2 (abs_nonneg _) ((abs_nonneg _).trans l3)
        calc _ ≤ _ := add_le_add m1 m2
          _ = _ := by ring)
      ((ae_restrict_of_ae (a.deriv s)).mono fun r hr => (dφ r).mul hr)
    change (∫ r in Icc 0 w, -(ψ r*z r s+φ r*a.d r s)) = _
    rw [integral_neg,f]
    simp [z,φw]
  constructor
  · exact iF.integral_prod_left.congr (Filter.Eventually.of_forall slice)
  · calc (∫ r in Icc 0 w, J r) = ∫ r in Icc 0 w, ∫ s, F (r,s) ∂arc L := by simp only [slice]
      _ = ∫ s, (∫ r in Icc 0 w, F (r,s)) ∂arc L := integral_integral_swap iF
      _ = _ := by simp only [line,integral_const_mul]

/-- The weak trace used in the collar estimate. -/
def trace (hw : 0 ≤ w) (cp : Continuous u.proj) (cZ : Continuous Z) (mZ : Measurable dZ)
    (bZ : ∃ C, ∀ p, ‖dZ p‖ ≤ C) :
    WeakTrace u (fun p => ‖dZ p‖^2+2*(Z p)^2) (∫ s, Z (u.proj (point s 0)) ∂arc L) (fun r => σ*r) where
  z r s := Z (u.proj (point s (σ*r)))
  d := a.d
  normal := by
    obtain ⟨A,hA⟩ := isCompact_univ.exists_bound_of_continuousOn cZ.continuousOn
    obtain ⟨B,hB⟩ := a.bounded
    obtain ⟨C,hC⟩ := bZ
    filter_upwards [ae_restrict_of_ae a.gradient] with r hr
    have cl : Continuous (fun s => u.proj (point s (σ*r))) :=
      cp.comp (point_slice (σ*r))
    refine ⟨bounded_integrable (cZ.comp cl).measurable (fun s => hA _ (mem_univ _)),
      bounded_integrable (a.measurable.comp measurable_prodMk_left) (hB r),
      bounded_integrable (B := C^2+2*A^2) (((mZ.comp cl.measurable).norm.pow_const 2).add
        (((cZ.comp cl).measurable.pow_const 2).const_mul 2)) (fun s => ?_),?_⟩
    · rw [abs_of_nonneg (by positivity)]
      have h := pow_le_pow_left₀ (norm_nonneg _) (hC (u.proj (point s (σ*r)))) 2
      have k := pow_le_pow_left₀ (norm_nonneg _) (hA (u.proj (point s (σ*r))) (mem_univ _)) 2
      rw [Real.norm_eq_abs,sq_abs] at k
      linarith
    · filter_upwards [hr] with s hs
      have h := pow_le_pow_left₀ (abs_nonneg _) hs 2
      rw [sq_abs] at h
      linarith
  weak φ ψ cφ cψ dφ φw := a.trace_law hw cp cZ φ ψ cφ cψ dφ φw
end Slope

#print axioms Slope.trace
end
end Klein.Core.Cylinder
