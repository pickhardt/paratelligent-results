import GeoBilinearResidue
import PeriodHodgeRiemann

/-! Passing from the classical Riemann relation in raw symplectic periods
to the probability-normalized Bolza Hodge basis. The factor i/(8π)
combines with 2πi to give the signed coefficient −1/4. -/
namespace Bolza.PC.Bilinear
open PeriodHodge
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

variable {B X : Type} (atlas : Atlas B X) (ev : Ambient →ₗ[ℂ] Ambient)
  (compare : ∀ v, Fixed.periods (atlas.reference v) = ev v)
  (normal : ∀ u v : Ambient, omega (atlas.reference u) (atlas.reference v) =
    (Complex.I / (8 * Real.pi : ℂ)) * (u 0*v 2+u 1*v 3-(v 0*u 2+v 1*u 3)))
  (d : Data ev)

include compare in
theorem read (i : Fin 4) : atlas.reference (d.raw i.val) = Fixed.form i.val := by
  apply Fixed.bijective.1
  rw [compare,d.comparison,Fixed.reference round_nonzero]

theorem raw_pairing {i j : ℕ} (hi : FiniteRegular i) (hj : FiniteRegular j)
    (a : Laurent i) (b : Laurent j) (h : 0 ≤ a.start) :
    cross (d.raw i) (d.raw j) = 2 * (Real.pi:ℂ) * Complex.I * a.pairing b := by
  rw [pairing]
  exact d.bilinear _ _ (monic_regular _ hi) (monic_regular _ hj)
    (expand a) (expand b) (fun k hk => lower a k (lt_of_lt_of_le hk h))

include compare normal d

theorem signed {i j : ℕ} (hi : i < 4) (hj : j < 4) (ri : FiniteRegular i)
    (rj : FiniteRegular j) (a : Laurent i) (b : Laurent j) (h : 0 ≤ a.start) :
    cupForm (Fixed.form i) (Fixed.form j) = -(a.pairing b) / 4 := by
  have e := normal (d.raw i) (d.raw j)
  change omega _ _ = _ * cross (d.raw i) (d.raw j) at e
  rw [read atlas ev compare d ⟨i,hi⟩,read atlas ev compare d ⟨j,hj⟩,
    raw_pairing ev d ri rj a b h] at e
  refine e.trans ?_
  have p : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  field_simp
  linear_combination (8 * (Real.pi:ℂ) * a.pairing b) * Complex.I_sq

theorem secondKind : SecondKind Fixed.form := by
  intro _ i j hi hj ri rj a b h
  rw [signed atlas ev compare normal d hi hj ri rj a b h,norm_div,norm_neg,Complex.norm_ofNat]
  have p := Real.pi_pos.ne'
  field_simp
  ring

#print axioms read
#print axioms raw_pairing
#print axioms signed
#print axioms secondKind
end
end Bolza.PC.Bilinear
