import Lean
import RTheorem

/-! # Statements and axioms of the main results

Run `lake env lean -s 65536 audit/Statements.lean` after `lake build`. It checks the
fields of the input structures, prints the hypotheses and the main theorems
with their full types, and lists the axioms they use. Saved output is in
Statements_output.txt.
-/
open Lean Bolza.Geo
set_option maxHeartbeats 0
set_option maxRecDepth 60000

run_cmd do
  let env ← getEnv
  for (n, fs) in #[
      (``CenterInputs, #[`mark,`sides,`res,`trace,`meas]),
      (``CentralSpectral, #[`mark,`sides,`res,`trace,`meas]),
      (``CentralBasis, #[`mark,`sides,`basis,`trace]),
      (``MarkedPeriods, #[`hom,`paths,`periods,`tests,`torelli,`H,`eh]),
      (``PeriodFrame, #[`hom,`paths,`primitives,`pairing,`torelli]),
      (``BettiPeriods, #[`a,`bound,`contour,`H,`eh]),
      (``ContourPeriods, #[`a,`ex,`contour,`H,`eh]),
      (``ClassicalPeriods, #[`a,`k,`ex,`H,`eh]),
      (``RawPeriods, #[`a,`k,`ex,`u,`H,`eh])] do
    let fields := getStructureFields env n
    if fields != fs then throwError "Unexpected inputs for {n}: {fields}"
    logInfo m!"{n} fields {fields}"

#print DiskExistence
#print ScalarResolution
#print HeatKernel
#print Natural.AffinePeriods
#print Paths.MonicPairing
#print MarkedPeriods
#print RealizesGap
#print firstEigenvalue
#check UniformDisk.betti
#check PeriodFrame.contour
#check Natural.localPotentials
#check Natural.Potentials.affine_ae
#check Quintic.FirstKind.linear
#check Paths.MonicPairing.full
#check MarkedPeriods.toBetti
#check MarkedPeriods.available_iff
#check same_eigenvalue
#check HeatKernel.trace
#check MarkedComparison.strict_pair
#check MarkedComparison.first_eigenvalue
#check MarkedComparison.maximizer
#check MarkedComparison.quantitative
#check MarkedComparison.near
#check MarkedComparison.strict
#check MarkedComparison.pair
#check MarkedComparison.stability_measured
#check MarkedComparison.close_pair
#check MarkedComparison.maximum
#check bolza
#check bolza_stability
#print axioms MarkedPeriods.toBetti
#print axioms same_eigenvalue
#print axioms bolza
#print axioms bolza_stability
