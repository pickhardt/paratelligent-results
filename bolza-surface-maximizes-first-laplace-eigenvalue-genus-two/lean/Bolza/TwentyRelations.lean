import NineteenActionMatrix

/-! # Relations of the three generators

F is conjugation, R a clockwise eighth turn and C the circular reflection.
The equalities are identities of maps on points, with outermost letter first. -/
namespace Bolza.Quasi.Mirrors
variable {X : Type}
structure Relations (F R C : X → X) : Prop where
  ff : ∀ x, F (F x) = x
  rr : ∀ x, R (R (R (R (R (R (R (R x))))))) = x
  cc : ∀ x, C (C x) = x
  fr : ∀ x, F (R x) = R (R (R (R (R (R (R (F x)))))))
  fc : ∀ x, F (C x) = C (F x)
  crc : ∀ x, C (R (C x)) = R (C (F (R x)))
  cr4 : ∀ x, C (R (R (R (R x)))) = R (R (R (R (C x))))
  pole : ∀ x, R (C (R (R (C x)))) = C (R (R (C (R (R (R x))))))

end Bolza.Quasi.Mirrors
