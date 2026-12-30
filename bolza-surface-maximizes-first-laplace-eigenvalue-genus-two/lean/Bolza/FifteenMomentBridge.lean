import FifteenLift
import FifteenJensen
import FifteenFourth
import FifteenSphere
import FourteenTensorBinary

/-! # The Jensen data of an actual pair of sections

Here the moment integrals, the variance and both odd norms are
taken with respect to a single probability measure on the same space.
No moment estimate on a quartic or an octic is an input.
-/
namespace Bolza.Crossing
open ChartTensor MeasureTheory
noncomputable section
set_option maxHeartbeats 2500000

def quadraticList (R : Bin₂) : ℕ → ℂ
  | 0 => R.a
  | 1 => R.b
  | _ => R.c

def quarticList (R : Bin₄) : ℕ → ℂ
  | 0 => R.a
  | 1 => R.b
  | 2 => R.c
  | 3 => R.d
  | _ => R.e

theorem form_two (R : Bin₂) (u v : ℂ) : form 2 (quadraticList R) u v = R.poly u v := by
  norm_num [form, Finset.sum_range_succ, mono, quadraticList, Bin₂.poly]
  ring

theorem form_four (R : Bin₄) (u v : ℂ) : form 4 (quarticList R) u v = R.poly u v := by
  norm_num [form, Finset.sum_range_succ, mono, quarticList, Bin₄.poly]
  ring

theorem bomb_two (R : Bin₂) : bomb 2 (quadraticList R) = R.sq := by
  norm_num [bomb, Finset.sum_range_succ, quadraticList, Bin₂.sq, Nat.choose]

theorem bomb_four (R : Bin₄) : bomb 4 (quarticList R) = R.sq := by
  norm_num [bomb, Finset.sum_range_succ, quarticList, Bin₄.sq, Nat.choose]

namespace JetPair
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] (P : JetPair ν)

theorem moments (D : ℕ) (c : ℕ → ℂ) {r : ℝ} (hb : bomb D c = r^2) (hr : r ≠ 0)
    (hm : (∫ x, P.U x ∂ν) = 2)
    (hd : ∀ x, 0 < P.U x ∧ P.rho x ≤ 2.74)
    (sphere : SphereLaw ν P.rho (P.direction 0) (P.direction 1))
    (hw : ∀ x, P.w (D+1) x = 1)
    (e : ∀ᵐ x ∂ν, 2 * B (D+1) P.u 0 1 x =
      B 1 P.u 0 1 x * form D c (P.u 0 0 x) (P.u 1 0 x)) :
    Nonempty (ChartMoments D r (Real.sqrt (P.mass (D+1) 0 1)) (6*P.H 0-4)) := by
  obtain ⟨iw,mw,isq,sq⟩ := sphere.orthogonal.normalized D c hb hr
  obtain ⟨ip,n⟩ := P.convert_integral D c hr (fun x => (hd x).1) hw e
  refine to_moments (fun x => (hd x).1.le) ?_ ?_ P.integrable_sq hm
    (P.variance hm).symm iw mw isq sq ip n
  · intro x
    dsimp
    positivity
  · intro x
    exact ⟨by unfold rho; positivity, (hd x).2⟩

theorem norms (R : Bin₂) (S : Bin₄) (hm : (∫ x, P.U x ∂ν) = 2)
    (hd : ∀ x, 0 < P.U x ∧ P.rho x ≤ 2.74)
    (sphere : SphereLaw ν P.rho (P.direction 0) (P.direction 1))
    (hw : ∀ j x, P.w j x = 1)
    (e : ∀ᵐ x ∂ν,
      2 * B 3 P.u 0 1 x = B 1 P.u 0 1 x * R.poly (P.u 0 0 x) (P.u 1 0 x) ∧
      2 * B 5 P.u 0 1 x = B 1 P.u 0 1 x * S.poly (P.u 0 0 x) (P.u 1 0 x)) :
    ∃ m : Bombieri P.third P.fifth (6*P.H 0-4),
      0 ≤ m.R3 ∧ 0 ≤ m.R5 ∧ R.sq = m.R3^2 ∧ S.sq = m.R5^2 := by
  have nr : R.sq = (Real.sqrt R.sq)^2 := (Real.sq_sqrt (by unfold Bin₂.sq; positivity)).symm
  have ns : S.sq = (Real.sqrt S.sq)^2 := (Real.sq_sqrt (by unfold Bin₄.sq; positivity)).symm
  refine ⟨⟨Real.sqrt R.sq, Real.sqrt S.sq, Real.sqrt_nonneg _, Real.sqrt_nonneg _,
    ?_,?_⟩,Real.sqrt_nonneg _, Real.sqrt_nonneg _,nr,ns⟩
  · intro h
    apply P.moments 2 (quadraticList R) ((bomb_two R).trans nr) h hm hd sphere (hw _)
    filter_upwards [e] with x hx
    rw [form_two]
    exact hx.1
  · intro h
    apply P.moments 4 (quarticList S) ((bomb_four S).trans ns) h hm hd sphere (hw _)
    filter_upwards [e] with x hx
    rw [form_four]
    exact hx.2

#print axioms norms
end JetPair
end
end Bolza.Crossing
