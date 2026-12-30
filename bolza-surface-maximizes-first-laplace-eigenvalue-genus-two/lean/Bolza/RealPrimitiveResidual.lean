import RealPrimitiveLine

/-! From the ordinary zero-period criterion to the Hodge splitting.
The two monic forms and their conjugates realize every period vector.
Subtract the corresponding harmonic combination and apply the de Rham
criterion to the residual form. -/
namespace Bolza.Geo
open PC PeriodSym.Curve GeoProducts Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
set_option maxHeartbeats 1900000

private theorem smooth_derivative {f : ℂ → ℂ} {t : ℂ} (h : ContDiffAt ℝ ∞ f t) :
    ∀ᶠ s in 𝓝 t, HasFDerivAt f (fderiv ℝ f s) s := by
  have k : ContDiffAt ℝ 1 f t := h.of_le (by simp)
  filter_upwards [k.eventually (by simp)] with s hs
  exact (hs.differentiableAt le_rfl).hasFDerivAt

variable {ρ : Point → ℝ}

def RegularModes (ρ : Point → ℝ) : Prop :=
  ∀ g : CurveGerm, ∀ x : Weights, ∃ f : ℂ → ℂ, AnalyticAt ℂ f g.t ∧ ∀ᶠ s in 𝓝 g.t,
    P (abscissa (g.point s)) ≠ 0 → ∀ v : ℂ,
    oneForm ρ x (g.point s) * (Real.sqrt (ρ (g.point s)) * deriv g.abscissa s * v) =
      f s * v

theorem LocallyExact.residual {α : TangentForm} (ha : LocallyExact ρ α) (modes : RegularModes ρ)
    (pr : AnalyticPrimitive) (x y : Weights) :
    LocallyExact ρ (α - harmonicForm ρ x y) := by
  intro g
  obtain ⟨f,hf,ef⟩ := ha g
  obtain ⟨u,hu,eu⟩ := modes g x
  obtain ⟨v,hv,ev⟩ := modes g y
  obtain ⟨U,hU,eU⟩ := pr u g.t hu
  obtain ⟨V,hV,eV⟩ := pr v g.t hv
  refine ⟨fun s => f s - (U s + conj (V s)),
    hf.sub (hU.add (Complex.conjCLE.contDiff.contDiffAt.comp g.t hV)),?_⟩
  filter_upwards [ef,eu,ev,eU,eV,smooth_derivative hf,smooth_derivative hU,
    smooth_derivative hV] with s a b c m n df dU dV
  intro hs w
  have h := df.sub (dU.add (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp s dV))
  have e : fderiv ℝ (fun r => f r - (U r + conj (V r))) s w =
      fderiv ℝ f s w - (fderiv ℝ U s w + conj (fderiv ℝ V s w)) :=
    congrArg (fun L : ℂ →L[ℝ] ℂ => L w) h.fderiv
  simp only [Pi.sub_apply,harmonicForm,a hs w,b hs w,c hs w,e,m w,n w]

theorem SinglePole.splitting_of_regular {c : IntegralHomology} (b : SinglePole c) (d : Density ρ) (modes : RegularModes ρ)
    (pr : AnalyticPrimitive) (law : PrimitiveLaw ρ b.basis) : HodgeSplitting ρ := by
  intro α hα
  obtain ⟨x,y,e⟩ := b.meromorphic.data.reference.components (fun i => line ρ (b.basis i) α)
  have vanish (i : Fin 4) : line ρ (b.basis i) (α - harmonicForm ρ x y) = 0 := by
    rw [subtract_harmonic d _ _ hα]
    exact sub_eq_zero.mpr (congrFun (e.trans (linePeriod_eq b 0 x y).symm) i)
  obtain ⟨w,hw⟩ := law _ (hα.residual modes pr x y) vanish
  refine ⟨w,x,y,?_⟩
  intro p hp z
  have he := hw p hp z
  simp only [Pi.sub_apply,harmonicForm,map_mul] at he
  rw [expandForm,← he]
  ring

#print axioms LocallyExact.residual
#print axioms SinglePole.splitting_of_regular
end
end Bolza.Geo
