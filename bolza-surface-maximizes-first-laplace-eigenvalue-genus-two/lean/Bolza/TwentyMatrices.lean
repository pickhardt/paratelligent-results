import TwentyMatricesSmall
import TwentyMatricesU

/-! # All three families satisfy the same generator relations -/
namespace Bolza.Quasi.Mirrors

theorem families :
    Relations (T 0) (T 1) (T 2) ∧
    Relations (U 0) (U 1) (U 2) ∧
    Relations (E 0) (E 1) (E 2) :=
  ⟨relT,relU,relE⟩

#print axioms families
end Bolza.Quasi.Mirrors
