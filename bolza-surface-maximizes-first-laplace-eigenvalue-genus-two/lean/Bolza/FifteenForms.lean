import FourteenProjective

/-! # Homogeneous forms from a projective connection

The five finite branch values and the coefficient at infinity determine
the accessory data. The same two homogeneous polynomials then represent
the cleared brackets for every admissible choice of local germs.
-/
namespace Bolza.ChartTensor
open Filter Topology
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000

private theorem branch_points (Y : Geo.Quintic) :
    ∃ r : Fin 5 → ℂ, Function.Injective r ∧ ∀ i, Y.f (r i) = 0 := by
  let Z := {z | Y.f z = 0}
  letI : Fintype Z := (Y.horner.count Y.simple).1.fintype
  have eq : Fintype.card Z = 5 := by
    have h : (ENat.card Z).toNat = 5 := Y.five
    rw [ENat.card_eq_coe_fintype_card, ENat.toNat_coe] at h
    exact h
  let d := (Fintype.equivFinOfCardEq eq).symm
  exact ⟨fun i => (d i).val, fun _ _ h => d.injective (Subtype.ext h), fun i => (d i).property⟩

/-- Construct the two binary forms from the branch polynomial, the
Schwarzian numerator and the change of basis. Homogeneity avoids division
by the first coordinate in the monic basis. -/
theorem forms_exist (Y : Geo.Quintic) (p : Quintic) (fiber : Y.f = p.eval)
    (T : Polynomial ℂ) (degree : T.natDegree ≤ 8) (infinity : T.coeff 8 = (3/8:ℂ))
    (finite : ∀ x, Y.f x = 0 → T.eval x = (3/8:ℂ) * (deriv Y.f x)^2)
    (C : Change) :
    ∃ (R : Bin₂) (S : Bin₄), ∀ (z : Pair ℂ) (x : ℂ),
      monic C z true = monic C z false * x →
      ∀ (Γ y : ℂ → ℂ), AnalyticAt ℂ Γ x → AnalyticAt ℂ y x → y x ≠ 0 →
        (∀ᶠ w in 𝓝 x, y w ^ 2 = Y.f w) →
        (∀ᶠ w in 𝓝 x, Y.f w ^ 2 * (deriv Γ w - Γ w ^ 2/2) = T.eval w) →
        R.poly (z false) (z true) = (monic C z false)^2 * (Y.f x^2 * Bracket.localBracket Γ y 3 x) ∧
        S.poly (z false) (z true) = (monic C z false)^4 * (Y.f x^3 * Bracket.localBracket Γ y 5 x) := by
  obtain ⟨r, hr, hp⟩ := branch_points Y
  obtain ⟨σ, τ, υ, k⟩ := Bracket.accessory p T degree infinity r hr
    (fun i => by rw [← fiber, hp]) (fun i => by rw [finite _ (hp i), fiber, (Bracket.dp p (r i)).deriv])
  let q : Quintic := {p with σ := σ, τ := τ, υ := υ}
  have hq : Y.f = q.eval := fiber
  have h₂ := (quadratic _ (third_symmetric C q true false)).2
  have h₄ := (quartic (adapt₄ C (fifth q q.n2)) (fourth_left C q q.n2 true false)
    (fun i => fourth_middle C q q.n2 i true false)
    (fun i j => fourth_right C q q.n2 i j true false)).2
  refine ⟨extract₂ (adapt₂ C (third q)), extract₄ (adapt₄ C (fifth q q.n2)), ?_⟩
  intro z x hz Γ y hΓ hy hn branch conn
  rw [hq] at branch conn ⊢
  have hB : Bracket.Branch q y x := ⟨hy, hn, branch⟩
  have hS : Bracket.Schwarzian q Γ x := by
    filter_upwards [hΓ.eventually_analyticAt, conn] with w hw hc
    exact ⟨hw.differentiableAt, hc.trans (k w)⟩
  constructor
  · rw [h₂ z, third_diagonal, Bracket.local_third q Γ y hΓ hB hS]
    dsimp only
    rw [hz]
    ring
  · rw [h₄ z, fifth_diagonal, Bracket.local_fifth q Γ y hΓ hB hS]
    dsimp only
    rw [hz]
    ring

#print axioms forms_exist
end
end Bolza.ChartTensor
