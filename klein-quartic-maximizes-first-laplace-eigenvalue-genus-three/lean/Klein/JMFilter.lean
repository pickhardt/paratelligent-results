import JMImage
namespace Klein.Stability
open Real Finset
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 30000

namespace ComplexColumn
open Symmetry
open Klein.Column (group class8 CMat frob frob_sq)
open Klein.Column.Trial (backward inverseIndex signedPhase signedPhase_norm)


def transports : Action
  | 0 => LinearMap.id
  | k+1 => shift (class8[k]?.getD default)

theorem norm (k : ℕ) (hk : k < 43) (A : CMat) : frob (transports k A) = frob A := by
  cases k with
  | zero => rfl
  | succ n =>
    have hn : n < class8.length := by rw [show class8.length = 42 by decide +kernel]; omega
    rw [transports,List.getElem?_eq_getElem hn,Option.getD]
    have h : class8[n] ∈ class8 := List.getElem_mem _
    exact sameNorm (List.mem_filter.mp h).1 A

theorem value_inv (s : Bool) :
    Klein.Column.classFactor true * (eigenvalue s : ℂ) = (if s then 1 else -1) := by
  have a : ((√2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  cases s <;> simp only [Klein.Column.classFactor,eigenvalue,Bool.false_eq_true,if_false,if_true,
      Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_ofNat] <;> field_simp

theorem central_entry {T : Table} {s : Bool} {a : Six T s} (m : Family a)
    (c : Conjugacy T) (x : Vec V) (i j : ℕ) :
    (∑ g, (flag T g:ℂ) * shift (item g) (mix m.base x) i j) =
      (eigenvalue s:ℂ)*mix m.base x i j := by
  have h (g : Symmetry.G) : shift (item g) (mix m.base x) =
      ∑ l, x l • mix m.base (a.R g l) := by
    change shift (item g) (∑ l, x l • m.base l) = _
    simp only [map_sum,map_smul,m.equiv]
  have q (u v : V) : (∑ g, (flag T g:ℂ)*(a.R g u v:ℂ)) =
      (delta u v:ℂ)*(eigenvalue s:ℂ) := by
    exact_mod_cast a.central_scalar c u v
  simp only [h,sum_apply,Pi.smul_apply,Complex.real_smul,mix_eval,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  have r (v : V) :
      (∑ g, (flag T g:ℂ) * ((x u:ℂ) * ((a.R g u v:ℂ) * m.base v i j))) =
      ((delta u v:ℂ)*(eigenvalue s:ℂ)) * ((x u:ℂ)*m.base v i j) := by
    rw [← q,sum_mul]
    exact sum_congr rfl (fun _ _ => by ring)
  simp [r,delta,apply_ite (Complex.ofReal),ite_mul]

theorem filter_basis {L : Symmetry.G → Equiv.Perm Symmetry.G} {e : ∀ g, L g g = 0}
    {s : Bool} {a : Six (Projective.table L e) s} (m : Family a)
    (c : Conjugacy (Projective.table L e)) (x : Vec V) :
    signedSum transports true (mix m.base x) =
      if s then mix m.base x else -mix m.base x := by
  funext i j
  have h := central_entry m c x i j
  have q := select (fun g => shift g (mix m.base x) i j)
  simp only [flag,Projective.table,apply_ite (Complex.ofReal),Complex.ofReal_one,
    Complex.ofReal_zero,ite_mul,one_mul,zero_mul] at h
  unfold signedSum
  simp only [transports]
  rw [q,h,← mul_assoc,value_inv]
  cases s <;> simp

#print axioms filter_basis
end ComplexColumn
end
end Klein.Stability
