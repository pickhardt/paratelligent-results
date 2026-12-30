import IRiemannData
import RealSign
import GaugeBase

/-! # Coordinates of a polarized period plane

The two elementary differentials span the plane. Its Hermitian form
is strictly positive there. Thus a change of integral coordinates
carrying one such plane into another has positive orientation.
-/
namespace Bolza.Geo
open PC PC.MarkedCycles PeriodHodge MeasureTheory Complex
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000

namespace Paths.Pairing
variable {q : Quintic} {b : Paths q} (h : b.Pairing)
include h

theorem injective_columns : Function.Injective b.columns := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  have f := q.linear_first (a 0) (a 1)
  have e := (h _ _ f f).faithful (q.horner.count q.simple).1 ha
  funext i
  fin_cases i
  · exact e.1
  · exact e.2

theorem columns_eq : LinearMap.range b.columns = b.plane := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨a,rfl⟩
    exact b.mem (q.linear_first _ _)
  · rw [LinearMap.finrank_range_of_inj h.injective_columns,h.rank]
    simp

theorem strict_linear {a b' : ℂ} (hn : a ≠ 0 ∨ b' ≠ 0) :
    let z := b.period (fun x => a+b'*x)
    0 < (factor * cross z (bar z)).re := by
  have f := q.linear_first a b'
  have r := h _ _ f f
  have pos : 0 < ∫ x, SheetPair.mass q.f (fun t => a+b'*t) x := by
    refine lt_of_le_of_ne (SheetPair.integral_nonneg_mass _ _) ?_
    intro e
    have g := SheetPair.faithful (q.horner.count q.simple).1
      (SheetPair.mass_integrable _ _ (r true).1) e.symm
    exact hn.elim (fun k => k g.1) (fun k => k g.2)
  have eq (x : ℝ) : factor * (-4 * I * (x : ℂ)) =
      ((x / (2 * Real.pi) : ℝ) : ℂ) := by
    unfold factor
    push_cast
    have hn : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    linear_combination (-8 * (Real.pi:ℂ) * (x:ℂ)) * I_sq
  dsimp only
  rw [r.square,eq,ofReal_re]
  exact div_pos pos (by positivity)

theorem strict {z : Ambient} (hz : z ∈ b.plane) (hn : z ≠ 0) :
    0 < (factor * cross z (bar z)).re := by
  rw [← h.columns_eq] at hz
  obtain ⟨a,rfl⟩ := hz
  apply h.strict_linear (a:=a 0) (b':=a 1)
  by_contra! ha
  have e : a = 0 := by
    funext i
    fin_cases i
    · exact ha.1
    · exact ha.2
  exact hn (e ▸ map_zero _)

theorem plane_eq {p : Quintic} {c : Paths p} (k : c.Pairing) (e : Change)
    (inc : ∀ z ∈ b.plane, Change.complexify e z ∈ c.plane) :
    b.plane.map (Change.complexify e).toLinearMap = c.plane := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨z,hz,rfl⟩
    exact inc z hz
  · exact ((Change.complexify e).finrank_map_eq _).trans (h.rank.trans k.rank.symm)

theorem oriented {p : Quintic} {c : Paths p} (k : c.Pairing) (e : Change)
    (inc : ∀ z ∈ b.plane, Change.complexify e z ∈ c.plane)
    (sgn : (∀ u v, symplectic u v = symplectic (e u) (e v)) ∨
      (∀ u v, symplectic u v = -symplectic (e u) (e v))) :
    ∀ u v, symplectic u v = symplectic (e u) (e v) := by
  rcases sgn with pos|neg
  · exact pos
  exfalso
  let z := b.period (fun x => 1 + 0*x)
  have good : 0 < (factor * cross z (bar z)).re :=
    h.strict_linear (a:=1) (b':=0) (Or.inl one_ne_zero)
  have bad := k.nonneg _ (inc z (b.mem (q.linear_first 1 0)))
  have real : bar (Change.complexify e z) = Change.complexify e (bar z) :=
    (Change.real e z).symm
  rw [real,reverse_cross e neg,mul_neg,Complex.neg_re] at bad
  exact (not_le_of_gt good) (neg_nonneg.mp bad)

#print axioms columns_eq
#print axioms strict
#print axioms plane_eq
#print axioms oriented
end Paths.Pairing
end
end Bolza.Geo
