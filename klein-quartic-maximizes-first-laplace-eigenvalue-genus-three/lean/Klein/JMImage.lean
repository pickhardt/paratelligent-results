import JMMatrix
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


def mix (A : V → CMat) : Vec V →ₗ[ℝ] CMat where
  toFun x := ∑ i, x i • A i
  map_add' := by intros; simp [add_smul,sum_add_distrib]
  map_smul' := by intros; simp [smul_sum,smul_smul]

theorem mix_eval (A : V → CMat) (x : Vec V) (i j : ℕ) :
    mix A x i j = ∑ l, (x l:ℂ)*A l i j := by
  change (∑ l, x l • A l) i j = _
  simp [sum_apply,Complex.real_smul]

theorem mix_pair (x : Vec V) (A : V → CMat) (B : CMat) :
    pair (mix A x) B = ∑ l, x l * pair (A l) B := by
  simp only [pair,mix_eval,sum_mul,Complex.re_sum,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,mul_sum,mul_sub,mul_assoc]
  rw [sum_comm (s := univ)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s := univ)]

theorem mix_mix (x y : Vec V) (A B : V → CMat) :
    pair (mix A x) (mix B y) = ∑ i, ∑ j, x i * y j * pair (A i) (B j) := by
  rw [mix_pair]
  apply sum_congr rfl
  intro i _
  rw [pair_symm,mix_pair,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [pair_symm (B j),mul_assoc]

theorem mix_trace (x : Vec V) (A : V → CMat) :
    trace (mix A x) = ∑ i, x i * trace (A i) := by
  simp only [trace,mix_eval,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,mul_sum]
  rw [sum_comm]

structure Family {T : Table} {s : Bool} (a : Six T s) where
  base : V → CMat
  equiv : ∀ g i, mix base (a.R g i) = shift (item g) (base i)

theorem member (g : Symmetry.G) : item g ∈ group := by
  exact List.get_mem _ _

namespace Family
variable {T : Table} {s t : Bool} {a : Six T s} {b : Six T t}
    (m : Family a) (n : Family b)

theorem trace_basis (i : V) : ComplexColumn.trace (m.base i) = 0 := by
  have h : (∑ g, ComplexColumn.trace (mix m.base (a.R g i))) = 0 := by
    simp only [mix_trace]
    rw [sum_comm]
    exact sum_eq_zero (fun j _ => by rw [← sum_mul,a.total,zero_mul])
  simp only [m.equiv,sameTrace (member _),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  norm_num at h
  exact h

theorem trace_all (x : Vec V) : ComplexColumn.trace (mix m.base x) = 0 := by
  simp only [mix_trace,m.trace_basis,mul_zero,sum_const_zero]

theorem average (i j : V) :
    336 * pair (m.base i) (n.base j) =
      ∑ k, ∑ l, (∑ g, a.R g i k*b.R g j l) * pair (m.base k) (n.base l) := by
  calc
    _ = ∑ g, pair (mix m.base (a.R g i)) (mix n.base (b.R g j)) := by
      simp only [m.equiv,n.equiv,samePair (member _),sum_const,card_univ,Fintype.card_fin,
        nsmul_eq_mul]
      norm_num
    _ = _ := by
      simp only [mix_mix]
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [sum_comm]
      apply sum_congr rfl
      intro l _
      rw [sum_mul]

def factor := (∑ i, pair (m.base i) (m.base i)) / 6

theorem factor_pos : 0 ≤ m.factor := by
  unfold factor
  simp only [self]
  positivity

theorem scalar (i j : V) : pair (m.base i) (m.base j) = delta i j * m.factor := by
  have z := m.average m i j
  simp only [same] at z
  have e : 336 * pair (m.base i) (m.base j) = 56 * delta i j * (∑ k, pair (m.base k) (m.base k)) := by
    rw [z,mul_sum]
    apply sum_congr rfl
    intro k _
    simp [delta]
  unfold factor
  linarith only [e]

theorem scaled (x : Vec V) :
    pair (mix m.base x) (mix m.base x) = dot x x * m.factor := by
  rw [mix_mix,dot,sum_mul]
  apply sum_congr rfl
  intro i _
  simp [m.scalar,delta]

theorem mixed {plus : Six T true} {minus : Six T false}
    (f : Family plus) (g : Family minus) (x y : Vec V) :
    pair (mix f.base x) (mix g.base y) = 0 := by
  have h (i j : V) : pair (f.base i) (g.base j) = 0 := by
    have z := f.average g i j
    simp only [opposite,zero_mul,sum_const_zero] at z
    linarith only [z]
  simp only [mix_mix,h,mul_zero,sum_const_zero]
#print axioms mixed
end Family
end ComplexColumn
end
end Klein.Stability
