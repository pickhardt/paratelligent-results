import FourteenTensorRegular
import FourteenBracketLocal
import FourteenColumnArea
import FourteenRescale

/-! A single centered equation and its two holomorphic differentials.
The regular locus uses derivatives before evaluation of the bracket
polynomials. -/
namespace Bolza.ChartTensor
open MeasureTheory
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 11000

structure LocalForms (p : Quintic) (r v : ℝ) where
  C : Change
  onto : Function.Surjective (monic C)
  R₃ : Bin₂
  R₅ : Bin₄
  rpos : 0 ≤ r
  vpos : 0 ≤ v
  norm₃ : R₃.sq = r^2
  norm₅ : R₅.sq = v^2
  germs : ∀ z, ordinary p C z →
    let u := monic C z false
    let x := monic C z true / u
    ∃ Γ y, AnalyticAt ℂ Γ x ∧ Bracket.Branch p y x ∧ Bracket.Schwarzian p Γ x ∧
      R₃.poly (z false) (z true) = u^2 * (p.eval x^2 * Bracket.localBracket Γ y 3 x) ∧
      R₅.poly (z false) (z true) = u^4 * (p.eval x^3 * Bracket.localBracket Γ y 5 x)

variable {p : Quintic} {r v : ℝ}

def LocalForms.brackets (l : LocalForms p r v) : BracketForms p r v :=
  BracketForms.of_regular l.C l.onto l.R₃ l.R₅ l.rpos l.vpos l.norm₃ l.norm₅
    (by
      intro z hz
      obtain ⟨Γ,y,hΓ,hy,hS,t,_⟩ := l.germs z hz
      rw [t, Bracket.local_third p Γ y hΓ hy hS, Bracket.third_regular p hz.2])
    (by
      intro z hz
      obtain ⟨Γ,y,hΓ,hy,hS,_,f⟩ := l.germs z hz
      rw [f, Bracket.local_fifth p Γ y hΓ hy hS, Bracket.fifth_regular p hz.2])

theorem LocalForms.zero (l : LocalForms p r v) (x : Pair ℂ) (h : mass (l.C x) = 0) :
    x false = 0 ∧ x true = 0 := by
  change ‖l.C x false‖^2 + ‖l.C x true‖^2 = 0 at h
  have hf : l.C x false = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖l.C x true‖])
  have ht : l.C x true = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖l.C x false‖])
  have test (i : Bool) : x i = 0 := by
    obtain ⟨z,hz⟩ := l.onto (unit i)
    have e := dot l.C z x
    rw [hz] at e
    cases i <;> simpa [contract,hf,ht,unit] using e.symm
  exact ⟨test false,test true⟩

structure Centered (X : Geo.Moduli) (g f var : ℝ) where
  m : Bombieri g f var
  p : Quintic
  Y : Geo.Quintic
  fiber : Y.f = p.eval
  surface : Y.moduli = X
  roots : ∀ z, p.eval z = 0 → ‖z‖ ≤ 1
  unitRoot : ∃ z, ‖z‖ = 1 ∧ p.eval z = 0
  l : LocalForms p m.R3 m.R5
  norm : ∀ x : Pair ℂ, mass (l.C x) =
    (∫ z : ℂ, ‖x false + x true*z‖^2 / ‖p.eval z‖)/(2*Real.pi)

namespace Centered
variable {X : Geo.Moduli} {g f var : ℝ} (A : Centered X g f var)

theorem radial (x : Pair ℂ) : Column.Radial A.p (x false) (x true) (mass (A.l.C x)) :=
  (Column.Polar.of_area A.roots (A.l.zero x) (A.norm x)).radial

theorem coarse : Evaluation A.p A.m.R3 A.m.R5 (6/5) 2 4 := by
  apply A.l.brackets.column (by norm_num)
  intro x i
  cases i
  · exact (A.radial x).coarse.1
  · exact (A.radial x).coarse.2

theorem fine (s : ∃ z, ‖z‖ < 0.16 ∧ A.p.eval z = 0) :
    Evaluation A.p A.m.R3 A.m.R5 0.801 2 4 := by
  apply A.l.brackets.column (by norm_num)
  intro x i
  cases i
  · exact ((A.radial x).fine s).1
  · exact ((A.radial x).fine s).2

theorem scale_exists (hg : g < 0.104) (hf : f < 7.82) (hv : var < 0.00554) :
    ∃ t : ℂ, t ≠ 0 ∧ (t^2)^4 = -A.p.d := by
  obtain ⟨z,hz,h⟩ := A.unitRoot
  obtain ⟨hr,hy⟩ := A.m.bounds hg hf hv
  obtain ⟨lo,hi⟩ := rootBounds (b:=A.p.b) (c:=A.p.c) (d:=A.p.d) (e:=A.p.e) hz h
  obtain ⟨b,c,e⟩ := firstBox (A.coarse.column hr hy (by norm_num) hi)
  have s := smallRoot b c e lo
  have sec := (A.fine s).column hr hy (by norm_num) hi
  have hd : 0.7615 < ‖A.p.d‖ := (secondBox sec).2.trans_le lo
  obtain ⟨a,ha,an⟩ := A.p.fourth (norm_pos_iff.mp (lt_trans (by norm_num) hd))
  have eq := Complex.cpow_nat_inv_pow a (n := 2) (by decide)
  refine ⟨_,?_,by rw [eq,ha]⟩
  intro ht
  rw [ht,zero_pow (by decide : 2 ≠ 0)] at eq
  exact an eq.symm

#print axioms scale_exists
end Centered
end
end Bolza.ChartTensor
