import TwentyRelations

/-! # Closing the last coset with the central half-turn

Write B = C R² C. The order-three relation gives
B = (R C F R)² = R C R⁻² C R. Since R⁴ commutes with C,
this is R B R⁵, so R B = B R³. -/
namespace Bolza.Quasi.Mirrors
set_option maxHeartbeats 900000

theorem of_basic {X : Type} {F R C : X → X}
    (ff : ∀ x, F (F x) = x)
    (rr : ∀ x, R (R (R (R (R (R (R (R x))))))) = x)
    (cc : ∀ x, C (C x) = x)
    (fr : ∀ x, F (R x) = R (R (R (R (R (R (R (F x))))))))
    (fc : ∀ x, F (C x) = C (F x))
    (crc : ∀ x, C (R (C x)) = R (C (F (R x))))
    (cr4 : ∀ x, C (R (R (R (R x)))) = R (R (R (R (C x))))) :
    Relations F R C := by
  refine ⟨ff,rr,cc,fr,fc,crc,cr4,?_⟩
  have b (x : X) :
      C (R (R (C x))) = R (C (R (R (C (R (R (R (R (R x))))))))) := by
    calc
      _ = C (R (C (C (R (C x))))) := by rw [cc]
      _ = R (C (F (R (R (C (F (R x))))))) := by rw [crc,crc]
      _ = _ := by rw [fr,fr,fc,ff,rr,← cr4]
  intro x
  have h := b (R (R (R x)))
  rw [rr] at h
  exact h.symm

#print axioms of_basic
end Bolza.Quasi.Mirrors
