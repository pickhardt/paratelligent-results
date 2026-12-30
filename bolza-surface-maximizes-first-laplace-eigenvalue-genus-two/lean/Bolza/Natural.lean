import NaturalExact
import NaturalRegular
import NaturalLoop

/-! The target period theorem implies the unit-frame pullback
comparison for every smooth homeomorphism of compactified curves. -/
namespace Bolza.Geo.Natural
open MeasureTheory PeriodSym.Curve GeoProducts PC PeriodHodge Quintic
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 1500000

theorem Primitives.pull {h : IntegralHomology} {paths : ∀ q : Quintic, Paths q}
    (laws : Primitives h paths) (ρ : Point → ℝ) (hp : ∀ p, 0 < ρ p) :
    ∀ q : Quintic, ∀ f : base.Curve ≃ₜ q.Curve, SmoothMap q f →
      ∀ g : ℂ → ℂ, q.FirstKind g → ∃ α : TangentForm, LocallyExact ρ α ∧
        (∀ᵐ p ∂SheetArea.measure ρ, ∃ k : ℂ, ∀ v, α p v = k * push ρ q f p v) ∧
        ∀ l : Cycle, line ρ l α =
          ∑ j, (h.read q (f ∘ base.loop l.x l.y) j : ℂ) * (paths q).period g j := by
  intro q f sm g hg
  obtain ⟨A,periods⟩ := laws q g hg
  refine ⟨A.form f ρ,A.local_form f sm ρ hp,?_,?_⟩
  · letI := SheetArea.nonatomic ρ
    filter_upwards [regular_full (SheetArea.measure ρ) (Equiv.refl Point), regular_image ρ f]
      with p hx he
    obtain ⟨z,hy,e⟩ := he
    exact ⟨_,A.form_eq f sm ρ p hx z hy e⟩
  · intro l
    rw [A.along_line f sm ρ hp l,periods _ (along_arc f sm l) (along_closed f l),
      along_loop]

theorem Primitives.standard {ρ : Point → ℝ} {s : PeriodLaws}
    (laws : Primitives s.hom s.paths) (d : Density ρ) : DeRhamPullback ρ s :=
  laws.pull ρ d.positive

#print axioms Primitives.pull
#print axioms Primitives.standard
end
end Bolza.Geo.Natural
