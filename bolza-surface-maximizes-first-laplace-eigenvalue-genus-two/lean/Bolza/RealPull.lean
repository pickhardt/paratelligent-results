import RealAssembly
import RealConformal

/-! Identification of the L² de Rham class with the actual integrals
along the chosen cycles of the source. The change of marking is the
transpose action on loops of the same smooth map. -/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve GeoProducts PC PeriodHodge
open scoped ComplexConjugate
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000

variable {ρ : Point → ℝ} {s : PeriodLaws} {b : SinglePole s.hom}
  {d : Density ρ} (u : Energy d)

theorem Energy.readForm {h : IntegralHomology} (r : SinglePole h)
    (p : r.meromorphic.data.reference.Canonical) (split : HodgeSplitting ρ)
    {a c : Point → ℂ} {α : TangentForm} (loc : LocallyExact ρ α)
    (lin : ComplexLinearFor ρ a c α) :
    ∃ w : Forms ρ × Forms ρ, (u.smooth p).closed w ∧
      (u.smooth p).periods w = (fun j => line ρ (r.basis j) α) ∧
      ∀ᵐ t ∂SheetArea.measure ρ, ∀ z : ℂ,
        w.1 t * endomorphism a c t z + conj (w.2 t) * conj (endomorphism a c t z) =
          Complex.I * (w.1 t * z + conj (w.2 t) * conj z) := by
  obtain ⟨w,x,y,h⟩ := split α loc
  obtain ⟨closed,periods⟩ := u.pair_periods p w x y
  refine ⟨u.pair w x y,closed,?_,?_⟩
  · rw [periods,← linePeriod_eq r w x y]
    funext j
    exact (line_eq ρ d.positive (r.basis j) α w x y h).symm
  · letI := SheetArea.nonatomic ρ
    filter_upwards [u.eval_pair w x y,lin,regular_full (SheetArea.measure ρ) (Equiv.refl Point)]
      with t he hl ht
    intro z
    rw [he,he,← h t ht,← h t ht,hl]

theorem DeRhamPullback.read (pull : DeRhamPullback ρ s) (r : SinglePole s.hom)
    {q : Quintic} {f : Quintic.base.Curve ≃ₜ q.Curve} (sm : SmoothMap q f)
    {a c : Point → ℂ} (cf : Conformal ρ a c q f) {e : Change}
    (act : ∀ l : unitInterval → Quintic.base.Curve, Continuous l → l 1 = l 0 →
      s.hom.read q (f ∘ l) = MarkedCycles.transpose e (s.hom.read Quintic.base l))
    (g : ℂ → ℂ) (hg : q.FirstKind g) :
    ∃ α : TangentForm, LocallyExact ρ α ∧ ComplexLinearFor ρ a c α ∧
      (fun j => line ρ (r.basis j) α) = Change.complexify e ((s.paths q).period g) := by
  obtain ⟨α,loc,fact,int⟩ := pull q f sm g hg
  refine ⟨α,loc,cf.differential fact,Eq.trans ?_ (r.basis_read _)⟩
  funext j
  rw [int,act _ (base_loop _) (base_closed _)]
  exact (MarkedCycles.dual e _ _).symm

#print axioms Energy.readForm
#print axioms DeRhamPullback.read
end
end Bolza.Geo
