import VSpace
import NABasis

/-! A spectral coordinate of eigenvalue zero pairs the field against
a constant vector. Polarization transports that pairing to the cut. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Space
open MeasureTheory
open scoped ComplexConjugate RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {g : ℝ}
  (a : Space H g)

theorem zeroAtom (i : ℕ) (hi : a.spectrum.eigen i = 0) :
    ∃ v : Vec, ∀ᵐ x ∂μ, a.repr (a.spectrum.atom i) x = v := by
  obtain ⟨w,hw,he⟩ := a.spectrum.domain (Expansion.delta i)
    (summable_of_ne_finset_zero (s:={i}) (fun n hn =>
      by simp [Expansion.delta,show n ≠ i by simpa using hn]))
    (summable_of_ne_finset_zero (s:={i}) (fun n hn =>
      by simp [Expansion.delta,show n ≠ i by simpa using hn]))
  have hu : a.domain.calculus.u w = a.spectrum.atom i :=
    a.spectrum.ext fun j => (he j).trans (a.spectrum.atom_at i j).symm
  have hl : a.domain.calculus.lap w = 0 := by
    apply a.spectrum.ext
    intro j
    rw [a.spectrum.diagonal w hw,he,map_zero,Pi.zero_apply]
    by_cases e : j = i <;> simp [Expansion.delta,e,hi]
  obtain ⟨v,hv⟩ := a.harmonic w hw hl
  rw [←hu]
  refine ⟨v,?_⟩
  filter_upwards [a.inclusion w,hv] with x e f
  exact e.trans f

theorem pair_constant {w : H} {v : Vec} (hv : ∀ᵐ x ∂μ, a.repr w x = v)
    (z : H) (h : Integrable (a.repr z) μ) :
    ⟪w,z⟫ = ⟪v,∫ x, a.repr z x ∂μ⟫ := by
  have hp : Integrable (fun x => ⟪v,a.repr z x⟫) μ := (innerSL ℝ v).integrable_comp h
  have eq : (∫ x, ⟪v,a.repr z x⟫ ∂μ) = ⟪v,∫ x, a.repr z x ∂μ⟫ :=
    (innerSL ℝ v).integral_comp_comm h
  have hm : (fun x => ‖a.repr (w-z) x‖^2) =ᵐ[μ]
      fun x => ‖a.repr w x‖^2 - 2 * ⟪v,a.repr z x⟫ + ‖a.repr z x‖^2 := by
    filter_upwards [hv] with x hx
    rw [map_sub,Pi.sub_apply,norm_sub_sq_real,hx]
  obtain ⟨iw,ew⟩ := a.isometry w
  obtain ⟨iz,ez⟩ := a.isometry z
  have e := (a.isometry (w-z)).2
  rw [integral_congr_ae hm,integral_add (iw.sub' (hp.const_mul 2)) iz,
    integral_sub iw (hp.const_mul 2),integral_const_mul,ew,ez,eq,norm_sub_sq_real] at e
  linarith only [e]

/-- Constant test fields recover each real component of a representative
from three integrable squared norms. -/
theorem repr_integrable (h : a.SmoothFields) (z : H) : Integrable (a.repr z) μ := by
  have component (v : Vec) : Integrable (fun x => ⟪v,a.repr z x⟫) μ := by
    obtain ⟨u,_,hu,-⟩ := a.constant h v
    let w := a.domain.u u
    have hi := (((a.isometry w).1.add (a.isometry z).1).sub (a.isometry (w-z)).1).div_const 2
    refine hi.congr ?_
    filter_upwards [a.inclusion u] with x hx
    have he : a.repr w x = v := hx.trans (hu x)
    simp only [Pi.sub_apply,Pi.add_apply,map_sub,norm_sub_sq_real,he]
    ring
  let b := stdOrthonormalBasis ℝ Vec
  have hi : Integrable (fun x => ∑ i, ⟪b i,a.repr z x⟫ • b i) μ :=
    integrable_finset_sum _ (fun i _ => (component (b i)).smul_const (b i))
  exact hi.congr (Filter.Eventually.of_forall fun x => b.sum_repr' (a.repr z x))

theorem constants (h : a.SmoothFields) : Atlas.Constants μ a.spectrum a.repr := by
  intro i hi
  obtain ⟨v,hv⟩ := a.zeroAtom i hi
  refine ⟨fun j => conj (v j),fun z => ?_⟩
  have hz := a.repr_integrable h z
  rw [←a.spectrum.atom_inner,a.pair_constant hv z hz,PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  have e : (∫ x, a.repr z x j ∂μ) = (∫ x, a.repr z x ∂μ) j :=
    ((PiLp.proj 2 (fun _ : Fin 8 => ℂ) j : Vec →L[ℂ] ℂ).restrictScalars ℝ).integral_comp_comm hz
  rw [e,real_inner_eq_re_inner (𝕜:=ℂ),RCLike.inner_apply']
  rfl

#print axioms zeroAtom
#print axioms pair_constant
#print axioms repr_integrable
#print axioms constants
end
end Klein.Stability.Tiles.Triangulation.Standard.Space
