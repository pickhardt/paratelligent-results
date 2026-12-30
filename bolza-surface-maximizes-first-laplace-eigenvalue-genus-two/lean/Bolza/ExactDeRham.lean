import RealPrimitiveLine

/-! Exactness in the ordinary affine coordinate. The de Rham comparison
uses all regular cycles and does not refer to the hyperbolic metric or to
a distinguished basis of paths. The comparison on meromorphic forms
already forces the four selected loops to read the four unit vectors. -/
namespace Bolza.Geo
open PC PeriodHodge MeasureTheory PeriodSym.Curve GeoProducts
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

/-- Integration of a smooth closed one-form gives a cohomology class,
and a form with vanishing class is the differential of a function.
The form is recorded in x coordinates, with local primitives tested on
both charts, including at ramification points and infinity. -/
def DeRhamExact (c : IntegralHomology) : Prop :=
  ∀ α : TangentForm, LocallyExact (fun _ => 1) α → ∃ z : Ambient,
    (∀ l : Cycle, (∫ t in Set.Ioc (0:ℝ) 1, α (visit l t) (deriv l.x t)) =
      ∑ j, (c.read Quintic.base (Quintic.base.loop l.x l.y) j : ℂ) * z j) ∧
    (z = 0 → ∃ w : functions, ∀ p, P (abscissa p) ≠ 0 → ∀ v, α p v = LocalX.D p w v)

namespace SinglePole
variable {c : IntegralHomology} (b : SinglePole c)

theorem basis_coords (i : Fin 4) :
    c.read Quintic.base (Quintic.base.loop (b.basis i).x (b.basis i).y) = Pi.single i 1 := by
  funext j
  have a := congrFun (b.basis_read (Pi.single j 1)) i
  change (∑ k, (c.read Quintic.base (Quintic.base.loop (b.basis i).x (b.basis i).y) k : ℂ) *
      (Pi.single j 1 : Ambient) k) = (Pi.single j 1 : Ambient) i at a
  simp only [Pi.single_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,
    if_true] at a
  by_cases e : i = j
  · subst j
    simp only [Pi.single_apply, if_true] at a ⊢
    exact_mod_cast a
  · simp only [Pi.single_apply, e, Ne.symm e, if_false] at a ⊢
    exact_mod_cast a

theorem primitive {ρ : Point → ℝ} (d : Density ρ) (ex : DeRhamExact c) :
    PrimitiveLaw ρ b.basis := by
  intro α localα vanish
  let β : TangentForm := fun p v => α p (Real.sqrt (ρ p) * v)
  have hβ : LocallyExact (fun _ => 1) β := by
    intro g
    obtain ⟨f,hf,e⟩ := localα g
    refine ⟨f,hf,?_⟩
    filter_upwards [e] with t ht
    intro hp v
    simpa only [β,Real.sqrt_one,Complex.ofReal_one,one_mul,mul_assoc] using ht hp v
  obtain ⟨z,e,exactness⟩ := ex β hβ
  have hz : z = 0 := by
    funext i
    have a := e (b.basis i)
    rw [b.basis_coords] at a
    simp only [Pi.single_apply,Int.cast_ite,Int.cast_one,Int.cast_zero,ite_mul,one_mul,
      zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true] at a
    exact a.symm.trans (vanish i)
  obtain ⟨w,hw⟩ := exactness hz
  refine ⟨w,?_⟩
  intro p hp v
  have hn : (Real.sqrt (ρ p) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (d.positive p)).ne'
  simpa only [β,mul_div_cancel₀ _ hn,dw] using hw p hp (v / Real.sqrt (ρ p))

#print axioms basis_coords
#print axioms primitive
end SinglePole
end
end Bolza.Geo
