import WBochnerGreen
import WCutoffGeometry
import WRaw

/-! # Constructing a global blend from the local polynomial germs

The raw L² field and the centered scalar formulas determine both the
glued field and its residual. The integration by parts hypothesis
concerns these functions. -/
namespace Bolza.Quasi.Weight
open MeasureTheory Filter Topology Radial Lens
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {raw u : L μ}

/-- A chart coefficient together with a placement of the principal and
two neighboring polynomial germs. -/
structure CenteredGerms (raw : L μ) where
  chart : X → ℂ → ℂ
  measurable : ∀ᶠ z in 𝓝 (0:ℂ), Measurable (fun x => chart x z)
  localForm : ∀ᵐ x ∂μ, ∃ (t : Family) (s : Pieces t) (P U V : ℂ → ℂ),
    PolynomialGerm P ∧ PolynomialGerm U ∧ PolynomialGerm V ∧
    Aligned (P 0) (U 0) ∧ Aligned (P 0) (V 0) ∧ raw x = star (P 0) ∧
    chart x =ᶠ[𝓝 0] fun z => 4 * blend P U V (dilate s.A) (dilate s.B) z

namespace CenteredGerms
variable (g : CenteredGerms raw)

def value (x : X) := star (g.chart x 0 / 4)

theorem local_overlap : ∀ᵐ x ∂μ, ∃ P U V a b, Overlap P U V a b ∧
    raw x = star (P 0) ∧ g.chart x =ᶠ[𝓝 0] fun z => 4 * blend P U V a b z := by
  filter_upwards [g.localForm] with x h
  obtain ⟨t,s,P,U,V,p,u,v,d,e,c,f⟩ := h
  exact ⟨P,U,V,_,_,overlap_of_placement s p u v d e,c,f⟩

theorem local_error : ∀ᵐ x ∂μ, ‖g.value x - raw x‖ ≤ 0.00000000001 := by
  filter_upwards [g.local_overlap] with x h
  obtain ⟨P,U,V,a,b,k,c,f⟩ := h
  rw [value,c,f.self_of_nhds,show 4 * blend P U V a b 0 / 4 = blend P U V a b 0 by ring,
    ← star_sub,norm_star]
  exact k.value

variable [IsFiniteMeasure μ]

theorem mem : MemLp g.value 2 μ := by
  have hm : AEStronglyMeasurable g.value μ :=
    (Complex.continuous_conj.measurable.comp (g.measurable.self_of_nhds.div_const 4)).aestronglyMeasurable
  have e : MemLp (fun x => g.value x - raw x) 2 μ :=
    MemLp.of_bound (hm.sub (Lp.memLp raw).aestronglyMeasurable) 0.00000000001 g.local_error
  have k := e.add (Lp.memLp raw)
  exact k.ae_eq (by filter_upwards with x; simp)

def smooth := g.mem.toLp _

def sectionData : CenteredSection (raw : X → ℂ) g.smooth :=
  ⟨g.chart,g.measurable,g.mem.coeFn_toLp,g.local_overlap⟩

end CenteredGerms

variable [IsFiniteMeasure μ]

def CenteredSection.toBlend (g : CenteredSection (raw : X → ℂ) u)
    (s : Lowering.DiskTests μ) (h : g.Green s) : Blend s.toLowering raw :=
  let a := g.exists_weak s h
  ⟨u,a.choose,a.choose_spec.1,a.choose_spec.2⟩

def CenteredGerms.toBlend (g : CenteredGerms raw) (s : Lowering.DiskTests μ)
    (h : g.sectionData.Green s) : Blend s.toLowering raw :=
  g.sectionData.toBlend s h

theorem CenteredGerms.projection (g : CenteredGerms raw) (s : Lowering.DiskTests μ)
    (h : g.sectionData.Green s) (vol : μ.real Set.univ = 4*Real.pi) :
    ‖s.toLowering.project raw - raw‖ ≤ budget + δ :=
  (g.toBlend s h).to_raw vol

#print axioms CenteredGerms.mem
#print axioms CenteredGerms.projection
end
end Bolza.Quasi.Weight
