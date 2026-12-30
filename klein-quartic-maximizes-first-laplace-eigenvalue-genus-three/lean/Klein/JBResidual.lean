import JBLaplace
import JBSeries
/-! Pointwise residual of the shifted Cartesian disk Laplacian.
The factor multiplying the ordinary trace is the square of the
inverse conformal factor. No inequality or polar chart is needed. -/
namespace Klein.Stability.Tiles
open MeasureTheory Real Finset KDensity Column
open scoped ComplexConjugate InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 29000


theorem opSum (z : ℂ) (u v n : ℕ) (h : u=0 ∨ v=0) :
    (∑ j ∈ range (n+1), (coeff (u+v) j:ℂ) *
        Jet.op (‖z‖^2) (Jet.mon z (u+j) (v+j))) =
      (Column.residual (u+v) n (‖z‖^2):ℂ) * (z^u * conj z^v) := by
  induction n with
  | zero =>
    rw [sum_range_succ,sum_range_zero,zero_add,Nat.add_zero,Nat.add_zero,
      Jet.start_op _ _ _ h,Column.residual,lap,expansion]
    push_cast
    ring
  | succ n ih =>
    rw [sum_range_succ,ih,Jet.mon_op z u v n h]
    unfold Column.residual
    rw [Column.lap,expansion]
    push_cast
    ring

theorem oneMode (z : ℂ) (i : ℕ) :
    (∑ j ∈ range 51, (coeff (freq i) j:ℂ) • combine i
      (Jet.op (‖z‖^2) (Jet.mon z (freq i+j) j))
      (Jet.op (‖z‖^2) (Jet.mon z j (freq i+j)))) =
    (Column.residual (freq i) 50 (‖z‖^2):ℂ) • combine i (z^freq i) (conj z^freq i) := by
  have p := opSum z (freq i) 0 50 (Or.inr rfl)
  have q := opSum z 0 (freq i) 50 (Or.inl rfl)
  simp only [Nat.zero_add,Nat.add_zero,pow_zero,one_mul,mul_one] at p q
  let a := fun j => (coeff (freq i) j:ℂ) *
      Jet.op (‖z‖^2) (Jet.mon z (freq i+j) j)
  let b := fun j => (coeff (freq i) j:ℂ) *
      Jet.op (‖z‖^2) (Jet.mon z j (freq i+j))
  calc
    _ = exactAmplitude i • ((∑ j ∈ range 51, a j) • mode false i +
        (∑ j ∈ range 51, b j) • mode true i) := by
      rw [sum_smul,sum_smul,← sum_add_distrib,smul_sum]
      apply sum_congr rfl
      intro j _
      unfold combine a b
      module
    _ = _ := by
      unfold a b
      rw [show 51=50+1 by rfl,p,q,combine]
      module

def shiftedJet (z : ℂ) : Vec :=
  -((factor z:ℂ)^2) • (partialDD z false false + partialDD z true true) - (ell:ℂ) • F z

theorem op_poly (z : ℂ) : shiftedJet z = poly z (Jet.op (‖z‖^2)) := by
  have t : poly z Jet.traceD = partialDD z false false + partialDD z true true := by
    simpa only [partialDD,Jet.traceD,one_mul,one_smul] using
      linearPoly z 1 1 (fun f => f.second false false) (fun f => f.second true true)
  have h : Jet.op (‖z‖^2) = fun f => -((factor z:ℂ)^2) * f.traceD + -(ell:ℂ) * f.value := by
    funext f
    rw [Jet.op,factor]
    push_cast
    ring
  rw [h,linearPoly _ _ _ Jet.traceD Jet.value,t,shiftedJet,F,neg_smul (ell:ℂ),sub_eq_add_neg]

theorem exact_shift (z : ℂ) : shiftedJet z = remainder z := by
  rw [op_poly,poly,remainder]
  exact sum_congr rfl (fun i _ => oneMode z i)

theorem actual_residual (z : ℂ) : ‖shiftedJet z‖ ≤ residualBound ‖z‖ := by
  rw [exact_shift]
  exact residual_bound _

#print axioms exact_shift
#print axioms actual_residual
end
end Klein.Stability.Tiles
