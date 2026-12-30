import Lean
import NSurface

/-! # Statement and axioms of the main theorem

Run `lake env lean -s 65536 audit/Statements.lean` after `lake build`. It prints the
main theorem, the records of classical facts that it takes as hypotheses, and the
axioms it uses. Saved output is in Statements_output.txt.
-/
open Klein Klein.Fuchs Klein.Hexagonal.Poisson

#check @Teichmuller.classical_maximum
#print axioms Teichmuller.classical_maximum

/-! (H1) The Klein quartic -/
#print QuarticAnalysis
#print QuarticSpectrum

/-! (H2) Its deformations -/
#print Teichmuller

/-! (H3) A surface with a large first eigenvalue -/
#print ClassicalAt
#print SurfaceFacts
#print Klein.CellComparison.Textbook
