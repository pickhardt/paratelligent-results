import WBochnerTests

/-! # Pulling a weight-one test through a generator

The derivative at the centered origin has no connection term.
The complex-linear part of a real derivative sends the frame
vector to that vector times its value at one. A reflection adds
a conjugation on each side. -/
namespace Bolza.Lowering
open Poincare Complex Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 17000

private theorem linear_part (K : ℂ →L[ℝ] ℂ) (z : ℂ) :
    K z + -I * K (z * I) = z * (K 1 + -I * K I) := by
  have k (w : ℂ) : K w = (w.re:ℂ)*K 1 + (w.im:ℂ)*K I := by
    rw [← Complex.real_smul,← Complex.real_smul,← map_smul,← map_smul,← map_add,
      Complex.real_smul,Complex.real_smul,mul_one,Complex.re_add_im]
  rw [k z,k (z*I),Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_neg]
  conv_rhs => lhs; rw [← Complex.re_add_im z]
  ring_nf
  rw [Complex.I_sq]
  ring

def testPull (i : Fin 3) (A : ℂ ≃ₗᵢ[ℝ] ℂ) (f : ℂ → ℂ) (z : ℂ) :=
  if i = 1 then A 1 * f (A z) else star (A 1 * f (A z))

private theorem pull_derivative {f : ℂ → ℂ} (i : Fin 3) (A : ℂ ≃ₗᵢ[ℝ] ℂ)
    (ori : ∀ v, A v = A 1 * (if i = 1 then v else star v))
    (hf : DifferentiableAt ℝ f 0) :
    D (-I) (testPull i A f) 0 =
      if i = 1 then (A 1)^2 * D (-I) f 0 else star ((A 1)^2 * D (-I) f 0) := by
  have ft : HasFDerivAt f (fderiv ℝ f 0) (A 0) := by
    rw [map_zero]
    exact hf.hasFDerivAt
  have chain := (ft.comp 0 A.hasFDerivAt).const_mul (A 1)
  let K := fderiv ℝ f 0
  have flat :
      (A 1 * K (A 1) + -I * (A 1 * K (A 1 * I))) * (1/2) =
        (A 1)^2 * D (-I) f 0 := by
    change _ = (A 1)^2 * ((K 1 + -I * K I)*(1/2))
    calc
      _ = A 1 * (K (A 1) + -I * K (A 1*I)) * (1/2) := by ring
      _ = _ := by rw [linear_part]; ring
  by_cases h : i = 1
  · have he : testPull i A f = fun z => A 1 * (f ∘ A) z := by
      funext z; exact if_pos h
    rw [he,if_pos h,D,chain.fderiv]
    change (A 1 * K (A 1) + -I * (A 1 * K (A I))) * (1/2) = _
    rw [ori I,if_pos h]
    exact flat
  · have he : testPull i A f = conjCLE ∘ (fun z => A 1 * (f ∘ A) z) := by
      funext z; exact if_neg h
    rw [he,if_neg h,D,(conjCLE.hasFDerivAt.comp 0 chain).fderiv,← flat]
    change (star (A 1 * K (A 1)) + -I * star (A 1 * K (A I))) * (1/2) = _
    rw [ori I,if_neg h]
    simp only [Complex.star_def,Complex.conj_I,mul_neg, map_neg, map_mul,map_add,
      map_div₀,map_one,map_ofNat]
    ring

theorem raised_pull {f u : ℂ → ℂ} (i : Fin 3) (A : ℂ ≃ₗᵢ[ℝ] ℂ)
    (ori : ∀ v, A v = A 1 * (if i = 1 then v else star v))
    (hf : DifferentiableAt ℝ f 0) (h : u =ᶠ[𝓝 0] testPull i A f) :
    raised u =
      if i = 1 then star ((A 1)^2) * raised f else star (star ((A 1)^2) * raised f) := by
  have hd : D (-I) u 0 = D (-I) (testPull i A f) 0 := by rw [D,D,h.fderiv_eq]
  simp only [raised,adj2,hd,pull_derivative i A ori hf,connection,star_zero,
    mul_zero,zero_mul,zero_sub,Complex.star_def,map_zero]
  split <;> simp only [map_mul,map_div₀,map_neg,map_ofNat,Complex.conj_conj] <;> ring

#print axioms raised_pull
end
end Bolza.Lowering
