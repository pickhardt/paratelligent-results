import FourteenAtlas
import FourteenTensorScale
import FourteenPolarization

/-! From the centered branch equation to a representative in the
period box. The same orthonormal forms are used at both scales. -/
namespace Bolza.ChartTensor.Centered
open PC
noncomputable section
set_option maxHeartbeats 4400000
set_option maxRecDepth 12000
variable {X : Geo.Moduli} {g f var : ℝ} (A : Centered X g f var)
    (B : Wide.Polarization) (r : SecondKind Fixed.form)

private theorem large (q : Quintic) (hd : q.d = -1)
    (box : q.box.within 0.083 0.172 0.041) (u v : ℂ) :
    Wide.Polarization → SecondKind Fixed.form →
    1.35*(‖u‖^2+‖v‖^2) ≤ Column.area q u v := by
  intro P R
  let a : Wide.Parameters := ⟨q.b,q.c,q.e,box.1,box.2.1,box.2.2⟩
  have e : q.eval = a.poly 1 := by
    funext z
    simp only [Quintic.eval,Wide.Parameters.poly,hd,a]
    ring
  unfold Column.area
  rw [e]
  exact a.area_lower P R u v

include B r in
theorem evidence {t : ℂ} (ht : t ≠ 0) (h : (t^2)^4 = -A.p.d) :
    ChartEvidence A.p.box (A.p.normalized t).box g f var := by
  let q := A.p.normalized t
  have ce := A.p.scaled_coeffs (a:=t^2) (pow_ne_zero 2 ht)
    (A.p.σ/t^2) (A.p.τ/t^4) (A.p.υ/t^6)
  refine ⟨A.m,A.p,q,rfl,rfl,A.unitRoot,A.coarse,A.fine,
    fun _ => ⟨t^2,h,ce⟩,?_⟩
  intro box
  apply (A.l.brackets.normalized ht h).operator
  intro x
  change 1.35*(‖x false‖^2+‖x true‖^2) ≤ mass (rediag A.l.C t x)
  rw [rediag_apply,A.norm]
  exact (large q rfl box (x false) (x true) B r).trans_eq
    (Column.area_scale A.p t (A.p.σ/t^2) (A.p.τ/t^4) (A.p.υ/t^6)
      (x false) (x true) ht h).symm

include A B r in
theorem representative (hg : g < 0.104) (hf : f < 7.82) (hv : var < 0.00554) :
    ∃ a : Parameters, (Geo.Quintic.target a).moduli = X := by
  obtain ⟨t,ht,h⟩ := A.scale_exists hg hf hv
  have s := (A.evidence B r ht h).enclose hg hf hv
  let q := A.p.normalized t
  let a : Parameters := ⟨q.b,q.c,q.e,s.1,s.2.1,s.2.2⟩
  refine ⟨a,?_⟩
  exact (A.p.scaled_moduli h (pow_ne_zero 2 ht) (A.p.σ/t^2) (A.p.τ/t^4) (A.p.υ/t^6)
    A.Y A.fiber a rfl rfl rfl).trans A.surface

#print axioms evidence
#print axioms representative
end
end Bolza.ChartTensor.Centered
