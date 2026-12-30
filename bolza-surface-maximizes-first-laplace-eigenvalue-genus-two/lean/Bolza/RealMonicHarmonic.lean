import RealMonic
import RealSplit

/-!
Use the computed two-dimensional span in the harmonic decomposition.
For the smooth derivative it suffices to test orthogonality against the
two monic forms. The periods and the Riemann relations are fixed by the
reference marking and the Gram calculation.
-/
namespace Bolza.Geo.Density
open MeasureTheory PeriodSym.Curve RealL2 GeoProducts
open scoped InnerProductSpace ComplexConjugate
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

variable {ρ : Point → ℝ} (d : Density ρ) {r : Reference} (p : r.Canonical)
    (del : functions →ₗ[ℂ] U (SheetArea.measure ρ))
    (stokes : ∀ w v : functions,
      ⟪del (functions.conjugation v),del w⟫_ℂ = ⟪del (functions.conjugation w),del v⟫_ℂ)
    (orthogonalToModes : ∀ i : Fin 2, ∀ w : functions, ⟪d.mode i,del w⟫_ℂ = 0)
    (dense : Dense {x : U (SheetArea.measure ρ) | ∃ w : functions, ∃ y ∈ d.space, x = del w + y})

include orthogonalToModes in
theorem orthogonal (y : U (SheetArea.measure ρ)) (hy : y ∈ d.space) (w : functions) :
    ⟪y,del w⟫_ℂ = 0 := by
  obtain ⟨a,b,e⟩ := d.expansion ⟨y,hy⟩
  have h := congrArg (fun z : d.space => z.val) e
  have h' : y = a • d.mode 0 + b • d.mode 1 := by
    simpa only [Submodule.coe_add,Submodule.coe_smul,d.basis_eq] using h
  rw [h']
  simp only [inner_add_left, inner_smul_left, orthogonalToModes, mul_zero, add_zero]

def harmonic : HarmonicData (SheetArea.measure ρ) where
  del := del
  hol := d.space
  riemannRoch := d.rank
  period := d.period r
  stokes := stokes
  orthogonal := d.orthogonal del orthogonalToModes
  dense := dense
  isotropic := d.isotropic p
  riemann := d.riemann p

theorem period_read (i : Fin 2) :
    (d.harmonic p del stokes orthogonalToModes dense).calculus.periods (d.mode i,0) =
      r.raw i :=
  ((d.harmonic p del stokes orthogonalToModes dense).periods_hol
    ⟨d.mode i,d.mode_mem i⟩).trans (d.period_mode r i)

def smooth : Smooth r (U (SheetArea.measure ρ)) ↥functions :=
  (d.harmonic p del stokes orthogonalToModes dense).calculus.smooth r d.mode d.mode_mem
    (d.period_read p del stokes orthogonalToModes dense)

theorem monic (i : Fin 2) :
    ∀ᵐ t ∂SheetArea.measure ρ, (d.smooth p del stokes orthogonalToModes dense).eta i t =
      abscissa t ^ i.val * (κ * PC.Fixed.scale)⁻¹ / ordinate t / Real.sqrt (ρ t) :=
  (d.harmonic p del stokes orthogonalToModes dense).calculus.monic r d.mode d.mode_mem
    (d.period_read p del stokes orthogonalToModes dense) abscissa ordinate ρ i (d.mode_regular i)

#print axioms harmonic
#print axioms smooth
#print axioms monic
end
end Bolza.Geo.Density
