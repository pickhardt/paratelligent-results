import FourteenClassical
import FourteenAccessory
import RealBranch

/-! The only data about the projective connection are its regular
local germs and the principal parts of its meromorphic Schwarzian.
The accessory parameters are recovered from the five branch values. -/
namespace Bolza.ChartTensor
open Filter Topology MeasureTheory
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000

structure Projective (X : Geo.Moduli) (g f V : ℝ) where
  m : Bombieri g f V
  b : ℂ
  c : ℂ
  d : ℂ
  e : ℂ
  Y : Geo.Quintic
  fiber : Y.f = (Quintic.mk b c d e 0 0 0).eval
  surface : Y.moduli = X
  roots : ∀ z, Y.f z = 0 → ‖z‖ ≤ 1
  unitRoot : ∃ z, ‖z‖ = 1 ∧ Y.f z = 0
  T : Polynomial ℂ
  degree : T.natDegree ≤ 8
  infinity : T.coeff 8 = (3/8:ℂ)
  finite : ∀ x, Y.f x = 0 → T.eval x = (3/8:ℂ) * (deriv Y.f x)^2
  C : Change
  onto : Function.Surjective (monic C)
  norm : ∀ x : Pair ℂ, mass (C x) =
    (∫ z : ℂ, ‖x false + x true*z‖^2 / ‖Y.f z‖)/(2*Real.pi)
  R₃ : Bin₂
  R₅ : Bin₄
  rpos : 0 ≤ m.R3
  vpos : 0 ≤ m.R5
  norm₃ : R₃.sq = m.R3^2
  norm₅ : R₅.sq = m.R5^2
  germs : ∀ z : Pair ℂ, monic C z false ≠ 0 →
    let u := monic C z false
    let x := monic C z true / u
    Y.f x ≠ 0 → ∃ (Γ y : ℂ → ℂ), AnalyticAt ℂ Γ x ∧ AnalyticAt ℂ y x ∧
      (∀ᶠ w in 𝓝 x, y w ^ 2 = Y.f w) ∧
      (∀ᶠ w in 𝓝 x, Y.f w ^ 2 * (deriv Γ w - Γ w ^ 2/2) = T.eval w) ∧
      R₃.poly (z false) (z true) = u^2 * (Y.f x^2 * Bracket.localBracket Γ y 3 x) ∧
      R₅.poly (z false) (z true) = u^4 * (Y.f x^3 * Bracket.localBracket Γ y 5 x)

private theorem points (Y : Geo.Quintic) :
    ∃ r : Fin 5 → ℂ, Function.Injective r ∧ ∀ i, Y.f (r i) = 0 := by
  let Z := {z | Y.f z = 0}
  letI : Fintype Z := (Y.horner.count Y.simple).1.fintype
  have eq : Fintype.card Z = 5 := by
    have h : (ENat.card Z).toNat = 5 := Y.five
    rw [ENat.card_eq_coe_fintype_card,ENat.toNat_coe] at h
    exact h
  let d := (Fintype.equivFinOfCardEq eq).symm
  exact ⟨fun i => (d i).val,fun _ _ h => d.injective (Subtype.ext h),fun i => (d i).property⟩

variable {X : Geo.Moduli} {g f V : ℝ}

theorem Projective.realize (A : Projective X g f V) : Nonempty (Centered X g f V) := by
  let p : Quintic := ⟨A.b,A.c,A.d,A.e,0,0,0⟩
  obtain ⟨r,hr,hp⟩ := points A.Y
  have eq : A.Y.f = p.eval := A.fiber
  obtain ⟨σ,τ,υ,k⟩ := Bracket.accessory p A.T A.degree A.infinity r hr
    (fun i => by rw [← eq,hp]) (fun i => by
      rw [A.finite _ (hp i),eq,(Bracket.dp p (r i)).deriv])
  let q : Quintic := {p with σ:=σ,τ:=τ,υ:=υ}
  have hq : A.Y.f = q.eval := eq
  have fields : ∃ l : LocalForms q A.m.R3 A.m.R5, l.C = A.C := by
    refine ⟨⟨A.C,A.onto,A.R₃,A.R₅,A.rpos,A.vpos,A.norm₃,A.norm₅,?_⟩,rfl⟩
    intro z hz
    obtain ⟨Γ,y,hΓ,hy,branch,conn,r₃,r₅⟩ := A.germs z hz.1 (by rw [hq]; exact hz.2)
    rw [hq] at branch conn r₃ r₅
    refine ⟨Γ,y,hΓ,⟨hy,?_,branch⟩,?_,r₃,r₅⟩
    · intro he
      exact hz.2 (by rw [← branch.self_of_nhds,he]; norm_num)
    · filter_upwards [hΓ.eventually_analyticAt,conn] with w hw hc
      exact ⟨hw.differentiableAt,hc.trans (k w)⟩
  obtain ⟨l,hl⟩ := fields
  refine ⟨⟨A.m,q,A.Y,hq,A.surface,by rw [← hq]; exact A.roots,
    by rw [← hq]; exact A.unitRoot,l,?_⟩⟩
  intro z
  rw [hl,← hq]
  exact A.norm z

#print axioms Projective.realize
end
end Bolza.ChartTensor
