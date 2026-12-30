import QDMeromorphic

/-! For a homogeneous quadratic section H, divide by X² on the affine
part. Multiplication by a coordinate gives the three differentials
to which the global residue theorem applies. -/
namespace Klein.Stability.Tiles.Triangulation
open Symmetry.Canonical Filter Topology Jets
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 29000

namespace Flex
variable (p : Flex)

theorem left_cone : ∀ᶠ t in 𝓝 (0:ℂ), Cone (p.left t) := by
  filter_upwards [p.local_model] with t h
  exact ⟨h.1.basepoint,h.1.canonical_curve⟩

theorem right_cone : ∀ᶠ t in 𝓝 (0:ℂ), Cone (p.right t) := by
  filter_upwards [p.local_model] with t h
  exact ⟨h.2.basepoint,h.2.canonical_curve⟩

theorem left_hol (i : Fin 3) : Hol (fun t => p.left t i) := by
  have h : Hol (fun t => p.P t i) := by
    fin_cases i
    · exact p.holo
    · exact analyticAt_id
    · exact analyticAt_const
  refine (p.lam_holo.fun_mul h).congr ?_
  filter_upwards [p.coefficients] with t e
  rw [left,e.1]
  rfl

theorem right_hol (i : Fin 3) : Hol (fun t => p.right t i) := by
  have h : Hol (fun t => p.Q t i) := by
    fin_cases i
    · exact analyticAt_id
    · exact analyticAt_const
    · exact p.holo
  refine (p.lam_holo.fun_mul h).congr ?_
  filter_upwards [p.coefficients] with t e
  rw [right,e.2]
  rfl

theorem left_ne : ∀ᶠ t in 𝓝[≠] (0:ℂ), p.left t 0 ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin,p.coefficients.filter_mono nhdsWithin_le_nhds,
    p.cubic.filter_mono nhdsWithin_le_nhds,p.unit.filter_mono nhdsWithin_le_nhds]
    with t ht e c h
  rw [left,e.1]
  change p.lam t * p.x t ≠ 0
  apply mul_ne_zero h
  intro u
  rw [u,zero_mul] at c
  exact neg_ne_zero.mpr (pow_ne_zero 3 (show t ≠ 0 from ht)) c.symm

theorem right_ne : ∀ᶠ t in 𝓝[≠] (0:ℂ), p.right t 0 ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin,p.coefficients.filter_mono nhdsWithin_le_nhds,
    p.unit.filter_mono nhdsWithin_le_nhds] with t ht e h
  rw [right,e.2]
  exact mul_ne_zero h (show t ≠ 0 from ht)

theorem left_origin : p.left 0 = ![0,0,-1] := by
  rw [left,p.coefficients.self_of_nhds.1]
  funext i
  fin_cases i <;> simp [lam,den,P,p.at_zero]

theorem right_origin : p.right 0 = ![0,-1,0] := by
  rw [right,p.coefficients.self_of_nhds.2]
  funext i
  fin_cases i <;> simp [lam,den,Q,p.at_zero]

end Flex

namespace CurveLaws
variable (L : CurveLaws) (H : Triple → ℂ) (s : ConeSection Cone 2 H)
include s

theorem holP : Hol (fun t => H (L.P.left t)) :=
  s.hol _ L.P.left_hol L.P.left_cone

theorem holQ : Hol (fun t => H (L.Q.right t)) :=
  s.hol _ L.Q.right_hol L.Q.right_cone

private theorem quotient : ConeSection Exterior 0 (fun p => H p / p 0^2) where
  scale p hp c hc := by
    rw [s.scale p hp.1 c hc,Pi.smul_apply,smul_eq_mul,mul_pow,pow_zero,one_mul,
      mul_div_mul_left _ _ (pow_ne_zero _ hc)]
  hol f hf h := (s.hol _ hf (h.mono (fun _ e => e.1))).fun_div ((hf 0).fun_pow 2)
    (pow_ne_zero _ h.self_of_nhds.2)

private theorem product (j : Fin 3) :
    ConeSection Exterior 1 (fun p => H p * p j / p 0^2) where
  scale p hp c hc := by
    rw [s.scale p hp.1 c hc,Pi.smul_apply,smul_eq_mul,Pi.smul_apply,smul_eq_mul,mul_pow,
      pow_one, mul_assoc (c^2), mul_div_mul_left _ _ (pow_ne_zero _ hc)]
    ring
  hol f hf h := ((s.hol _ hf (h.mono (fun _ e => e.1))).fun_mul (hf j)).fun_div
    ((hf 0).fun_pow 2) (pow_ne_zero _ h.self_of_nhds.2)

omit s in
private theorem extends_zero (V : ℂ → Triple) (f : Jets.F) (hf : Hol f)
    (ne : ∀ᶠ t in 𝓝[≠] (0:ℂ), V t 0 ≠ 0)
    (e : ∀ᶠ t in 𝓝 (0:ℂ), H (V t) = V t 0 ^ 2 * f t) :
    ExtendsAt (fun p => H p / p 0^2) V 0 f := by
  refine ⟨hf,?_⟩
  filter_upwards [ne,e.filter_mono nhdsWithin_le_nhds] with t ht he
  rw [pow_zero,one_mul,eq_div_iff (pow_ne_zero _ ht),he,mul_comm]

omit s in
private theorem extends_product (V : ℂ → Triple) (j : Fin 3) (n : ℕ) (f : Jets.F)
    (hf : Hol f) (ne : ∀ᶠ t in 𝓝[≠] (0:ℂ), V t 0 ≠ 0)
    (e : ∀ᶠ t in 𝓝 (0:ℂ), f t * V t 0 ^ 2 = t^n * H (V t) * V t j) :
    ExtendsAt (fun p => H p * p j / p 0^2) V n f := by
  refine ⟨hf,?_⟩
  filter_upwards [ne,e.filter_mono nhdsWithin_le_nhds] with t ht he
  rw [← mul_div_assoc,eq_div_iff (pow_ne_zero _ ht),he,mul_assoc]

theorem vanish (f g : Jets.F) (hf : Hol f) (hg : Hol g)
    (e : ∀ᶠ t in 𝓝 (0:ℂ), H (L.P.left t) = L.P.left t 0 ^ 2 * f t)
    (u : ∀ᶠ t in 𝓝 (0:ℂ), H (L.Q.right t) = L.Q.right t 0 ^ 2 * g t)
    (v : H ![1,0,0] = 0) : ∀ p, Cone p → H p = 0 := by
  intro p hp
  by_cases hx : p 0 = 0
  · rcases flex_support hp.1 hp.2 hx with ⟨hy,hz⟩ | ⟨hz,hy⟩
    · have hpz : p = (-p 2) • L.P.left 0 := by
        rw [L.P.left_origin]
        funext i
        fin_cases i <;> simp [hx,hy]
      have y : H (L.P.left 0) = 0 := by
        rw [e.self_of_nhds,L.P.left_origin]
        simp
      rw [hpz,s.scale _ L.P.left_cone.self_of_nhds _ (neg_ne_zero.mpr hz),y,mul_zero]
    · have hpy : p = (-p 1) • L.Q.right 0 := by
        rw [L.Q.right_origin]
        funext i
        fin_cases i <;> simp [hx,hz]
      have z : H (L.Q.right 0) = 0 := by
        rw [u.self_of_nhds,L.Q.right_origin]
        simp
      rw [hpy,s.scale _ L.Q.right_cone.self_of_nhds _ (neg_ne_zero.mpr hy),z,mul_zero]
  have t := L.constant _ (quotient H s) f g
    (extends_zero H _ _ hf L.P.left_ne e) (extends_zero H _ _ hg L.Q.right_ne u)
    p ⟨hp,hx⟩
  rw [v,zero_div] at t
  exact (div_eq_zero_iff.mp t).resolve_right (pow_ne_zero 2 hx)

theorem sum (j : Fin 3) (f g : Jets.F) (hf : Hol f) (hg : Hol g)
    (e : ∀ᶠ t in 𝓝 (0:ℂ), f t * L.P.left t 0 ^ 2 = t^6 * H (L.P.left t) * L.P.left t j)
    (u : ∀ᶠ t in 𝓝 (0:ℂ), g t * L.Q.right t 0 ^ 2 = t^2 * H (L.Q.right t) * L.Q.right t j) :
    coeff 5 f + coeff 1 g = 0 :=
  L.residues _ (product H s j) 5 1 f g
    (extends_product H _ j _ _ hf L.P.left_ne e)
    (extends_product H _ j _ _ hg L.Q.right_ne u)

#print axioms holP
#print axioms holQ
#print axioms vanish
#print axioms sum
end CurveLaws
end
end Klein.Stability.Tiles.Triangulation
