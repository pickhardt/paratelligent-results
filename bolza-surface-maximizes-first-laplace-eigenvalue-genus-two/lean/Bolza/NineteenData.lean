import EighteenGlobal

/-! # Localization and the two trials for any realization of the central data -/
namespace Bolza.Geo
open PeriodSym.Curve PC
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 7600000
set_option maxRecDepth 19000

structure ComparisonData {ρ : Point → ℝ} (m : HyperbolicData ρ) (M : UniformFamily) (samples : Deformation.Samples) where
  s : Separate
  k : BilinearLaws ρ s.hom
  t : Natural.Primitives s.hom s.paths
  ex : DeRhamExact s.hom
  u : Energy m.density
  H : SurfaceLaw
  eh : ClassicalEhresmann
  transport : TransportedPeriods s.hom
  data : ∀ x, 3.838886 ≤ gapOf M x → Crossing.CurveForms (M x)
  directions : ∀ x r, 3.838886 ≤ gapOf M x →
    Deformed m.density x r → ∀ ht : 0 < r, r < 0.032845 →
    Deformation.Fields (M x).ν (M x).cover r (samples.coeff (gap_nonneg M Quintic.base.moduli))
      (samples.matrix (gap_nonneg M Quintic.base.moduli)) ht

namespace ComparisonData
variable {ρ : Point → ℝ} {m : HyperbolicData ρ} {M : UniformFamily}
    {samples : Deformation.Samples} (a : ComparisonData m M samples)
    (bound : 3.838886 ≤ gapOf M Quintic.base.moduli ∧ gapOf M Quintic.base.moduli ≤ 3.838889)
include a bound

theorem quantitative (x : Moduli) (high : 3.838886 ≤ gapOf M x) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 0.032845 ∧ Deformed m.density x r ∧
      (r = 0 → x = Quintic.base.moduli) ∧
      gapOf M x - gapOf M Quintic.base.moduli ≤ -0.06367*r^2 := by
  obtain ⟨f⟩ := (a.data x high).forms
  obtain ⟨h,size,_,q,φ,real,same⟩ := UniformContours.from_uniformized
    a.s m a.k a.t a.ex a.u a.H a.eh a.transport f high
  have rep : Deformed m.density x ‖h‖ :=
    ⟨h,rfl,by linarith only [size],q,φ,real,same⟩
  have zero (e : ‖h‖ = 0) : x = Quintic.base.moduli :=
    UniformContours.origin a.s m a.k a.t a.ex a.u a.H x (e ▸ rep)
  refine ⟨‖h‖,norm_nonneg _,size,rep,zero,?_⟩
  rcases (norm_nonneg h).eq_or_lt with e|pos
  · rw [zero e.symm,← e]
    norm_num
  · letI := (M x).prob
    exact Deformation.Samples.drop (s := samples) (h := gap_nonneg M Quintic.base.moduli)
      (a.directions x ‖h‖ high rep pos size).directions pos size.le
      bound.1 bound.2

theorem maximizer (x : Moduli) :
    gapOf M x ≤ gapOf M Quintic.base.moduli ∧
    (gapOf M x = gapOf M Quintic.base.moduli ↔ x = Quintic.base.moduli) := by
  have strict (ne : x ≠ Quintic.base.moduli) : gapOf M x < gapOf M Quintic.base.moduli := by
    rcases lt_or_ge (gapOf M x) 3.838886 with low|high
    · exact low.trans_le bound.1
    obtain ⟨r,_,_,_,zero,h⟩ := a.quantitative bound x high
    have nz : r ≠ 0 := fun e => ne (zero e)
    linarith only [h,sq_pos_of_ne_zero nz]
  by_cases h : x = Quintic.base.moduli
  · simp [h]
  exact ⟨(strict h).le,⟨fun eq => False.elim ((strict h).ne eq),fun e => congrArg (gapOf M) e⟩⟩

#print axioms quantitative
#print axioms maximizer
end ComparisonData
end
end Bolza.Geo
