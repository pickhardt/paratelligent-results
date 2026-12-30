import GSHermitian
import GSTrace

/-! # Entrywise crossing and an unrestricted primitive-power trace

Only a scalar and eight traceless coordinates are shared between
diagonalizations. Compression, maximization, the two scalar certificates,
all cutoffs and the primitive-versus-repeat split are internal to Lean. -/
namespace Klein
noncomputable section
variable {lam l : ℕ → ℝ}


def EntryCrossing.frame (a : EntryCrossing lam) (b : TestData lam l) (gap : G ≤ lam 0) : SpectralFrame lam :=
  a.crossing.frame b.ordered gap b.selberg.spectral_unbounded

theorem EntryCrossing.cluster (a : EntryCrossing lam) (b : TestData lam l) (gap : G ≤ lam 0) : excess lam < 0.0142 :=
  (a.frame b gap).bound b.ordered gap

def HermitianCrossing.frame (a : HermitianCrossing lam) (b : TestData lam l)
    (gap : G ≤ lam 0) : SpectralFrame lam :=
  a.entries.frame b gap

theorem HermitianCrossing.cluster (a : HermitianCrossing lam) (b : TestData lam l)
    (gap : G ≤ lam 0) : excess lam < 0.0142 :=
  a.entries.cluster b gap

#print axioms HermitianCrossing.frame
#print axioms HermitianCrossing.cluster
#print axioms EntryCrossing.frame
#print axioms EntryCrossing.cluster
#print axioms TestData.tests
end
end Klein
