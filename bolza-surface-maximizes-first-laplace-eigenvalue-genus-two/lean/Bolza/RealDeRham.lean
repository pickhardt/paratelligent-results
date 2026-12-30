import RealTangent
import RealPeriods

/-! Differential forms are evaluated in the unit frame at regular
affine points. Local exactness is tested with smooth primitives in
both charts, also across infinity and the branch points. -/
namespace Bolza.Geo
open MeasureTheory PeriodSym.Curve GeoProducts PC PeriodHodge
open scoped ComplexConjugate ContDiff Topology
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000

def CurveGerm.abscissa (g : CurveGerm) : ℂ → ℂ :=
  if g.reciprocal then fun t => (g.x t)⁻¹ else g.x

def LocallyExact (ρ : Point → ℝ) (α : TangentForm) : Prop :=
  ∀ g : CurveGerm, ∃ f : ℂ → ℂ, ContDiffAt ℝ ∞ f g.t ∧
    ∀ᶠ t in 𝓝 g.t, P (abscissa (g.point t)) ≠ 0 → ∀ v : ℂ,
      α (g.point t) (Real.sqrt (ρ (g.point t)) * deriv g.abscissa t * v) = fderiv ℝ f t v

/-- The ordinary smooth de Rham splitting into an exact form and the two
types of harmonic forms. It has no reference to a changing curve. -/
def HodgeSplitting (ρ : Point → ℝ) : Prop :=
  ∀ α : TangentForm, LocallyExact ρ α → ∃ w : functions, ∃ x y : Weights,
    ∀ p : Point, P (abscissa p) ≠ 0 → ∀ v, α p v = expandForm ρ w x y p v

def ComplexLinearFor (ρ : Point → ℝ) (a c : Point → ℂ) (α : TangentForm) : Prop :=
  ∀ᵐ p ∂SheetArea.measure ρ, ∀ v : ℂ, α p (endomorphism a c p v) = Complex.I * α p v

namespace SinglePole
variable {c : IntegralHomology} (b : SinglePole c)

/-- The coordinates read on the four central basis curves are forced by
the period comparison. This uses conjugation and the two holomorphic
columns, with no further condition on the integer matrix. -/
theorem basis_read (v : Ambient) :
    evaluate (fun i => c.cycles.start (b.basis i)) v = v := by
  let r := b.meromorphic.data.reference
  let δ : Curves := fun i => c.cycles.start (b.basis i)
  have test (j : Fin 2) : evaluate δ (r.raw j) = r.raw j := by
    funext i
    exact b.meromorphic.data.deRham (Bilinear.monic j.val)
      (Bilinear.monic_regular j.val (finite_regular j.val))
      ⟨Bilinear.expand (Laurent.expansion j.val)⟩ (b.basis i)
  change evaluate δ v = v
  rw [← r.undo v,r.synth]
  simp only [map_smul,map_add,eval_bar,test]

#print axioms basis_read
end SinglePole

/-- A positive change of marking is determined by how its homeomorphism
acts on loops. No Hodge or complex-linearity condition enters here. -/
def Positive (c : IntegralHomology) (q : Quintic) (f : Quintic.base.Curve ≃ₜ q.Curve) : Prop :=
  ∃ e : Change, (∀ u v, symplectic u v = symplectic (e u) (e v)) ∧
    ∀ l : unitInterval → Quintic.base.Curve, Continuous l → l 1 = l 0 →
      c.read q (f ∘ l) = MarkedCycles.transpose e (c.read Quintic.base l)

theorem base_loop (v : Cycle) : Continuous (Quintic.base.loop v.x v.y) :=
  Quintic.Charts.loop_cont Quintic.base Quintic.base.canonical
    ⟨v.diff,v.smooth,v.y_cont,v.closedX,v.closedY,v.equation,v.y_ne⟩

theorem base_closed (v : Cycle) : Quintic.base.loop v.x v.y 1 = Quintic.base.loop v.x v.y 0 :=
  congrArg Quintic.base.aff (Prod.ext v.closedX v.closedY)

#print axioms base_loop
end
end Bolza.Geo
