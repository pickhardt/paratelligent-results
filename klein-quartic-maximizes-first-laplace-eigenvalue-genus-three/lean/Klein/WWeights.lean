import WWeight

/-! The weighted interior and boundary integrals are norms and
pairings in the actual L² spaces of faces and sides. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Finset Real
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3700000
set_option maxRecDepth 34000

theorem weighted_norms (f : RealL2 μ) :
    ‖Cmul f‖^2 = (∫ p, (2*cosh (pole.r p))^2 * (f p)^2 ∂μ) ∧
    ‖Xmul f‖^2 + ‖Ymul f‖^2 = ∫ p, sinh (pole.r p)^2 * (f p)^2 ∂μ := by
  constructor
  · rw [←(normL2 (Cmul f)).2]
    apply integral_congr_ae
    filter_upwards [cmul_ae f] with p e
    rw [e,mul_pow]
  · have x := normL2 (Xmul f)
    have y := normL2 (Ymul f)
    rw [←x.2,←y.2,←integral_add x.1 y.1]
    apply integral_congr_ae
    filter_upwards [xmul_ae f,ymul_ae f] with p e h
    rw [e,h,mul_pow,mul_pow,←add_mul,Radial.radial_length]

theorem weighted_edge (f : RealL2 ν) :
    Integrable (fun p => sinh (pole.d p) * (f p)^2) ν ∧
    (∫ p, sinh (pole.d p) * (f p)^2 ∂ν) = ⟪f,Dmul f⟫ := by
  have e : (fun p => sinh (pole.d p) * (f p)^2) =ᵐ[ν] fun p => f p * Dmul f p := by
    filter_upwards [dmul_ae f] with p h
    rw [h]
    ring
  rw [innerL2]
  exact ⟨((Lp.memLp f).integrable_mul (Lp.memLp (Dmul f))).congr e.symm,integral_congr_ae e⟩

#print axioms weighted_norms
#print axioms weighted_edge
end
end Klein.Stability.Tiles.Triangulation.Standard
