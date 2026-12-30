import RSeven

/-! The norm of a relation in the power basis vanishes. Modulo two,
the cubic is irreducible, so only the zero triple has vanishing norm.
Dividing through by two gives descent on the sum of the absolute values. -/
namespace Klein.Stability.Tiles.Triangulation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 29000

private def fieldNorm {R : Type} [CommRing R] (a b c : R) : R :=
  a^3-a^2*b+5*a^2*c-2*a*b^2-a*b*c+6*a*c^2+b^3-b^2*c-2*b*c^2+c^3

private theorem norm_zero {x a b c : ℝ} (h : cubic x = 0)
    (hz : a+b*x+c*x^2 = 0) : fieldNorm a b c = 0 := by
  unfold cubic at h
  unfold fieldNorm
  linear_combination
    (2*a*b*c-a*c^2-b^3+b^2*c+2*b*c^2-c^3+x*(a*c^2-b^2*c+b*c^2+2*c^3)) * h +
    (a^2-a*b+5*a*c-2*b^2+b*c+5*c^2+x^2*(-a*c+b^2-b*c-2*c^2)+x*(-a*b+b^2-b*c-c^2)) * hz

private theorem norm_mod_two : ∀ a b c : ZMod 2, fieldNorm a b c = 0 →
    a = 0 ∧ b = 0 ∧ c = 0 := by decide

private theorem relation_even {x : ℝ} (h : cubic x = 0) (a b c : ℤ)
    (hz : (a:ℝ)+b*x+c*x^2 = 0) : 2 ∣ a ∧ 2 ∣ b ∧ 2 ∣ c := by
  have e : fieldNorm a b c = 0 := by
    have p := norm_zero h hz
    unfold fieldNorm at *
    exact_mod_cast p
  have e' := congrArg (fun z : ℤ => (z : ZMod 2)) e
  dsimp only at e'
  unfold fieldNorm at e'
  push_cast at e'
  have t := norm_mod_two a b c e'
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 2).mp t.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 2).mp t.2.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd c 2).mp t.2.2⟩

theorem cubic_unique {x : ℝ} (h : cubic x = 0) (a b c : ℤ)
    (hz : (a:ℝ)+b*x+c*x^2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  induction mass : a.natAbs + b.natAbs + c.natAbs using Nat.strong_induction_on
      generalizing a b c with
  | h n ih =>
    by_cases e : n = 0
    · omega
    obtain ⟨⟨d,rfl⟩,⟨f,rfl⟩,⟨g,rfl⟩⟩ := relation_even h a b c hz
    have smaller : d.natAbs + f.natAbs + g.natAbs < n := by omega
    have hz' : (d:ℝ)+f*x+g*x^2 = 0 := by
      push_cast at hz
      linear_combination hz / 2
    obtain ⟨rfl,rfl,rfl⟩ := ih _ smaller d f g hz' rfl
    simp

#print axioms cubic_unique
end
end Klein.Stability.Tiles.Triangulation
