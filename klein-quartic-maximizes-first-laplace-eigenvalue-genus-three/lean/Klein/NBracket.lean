import HSpectral
import Mathlib.RingTheory.Derivation.Basic

/-! # Brackets of holomorphic forms
Rankin and Cohen's brackets of two forms of weight two, written with the raising and
lowering operators of the frame bundle. Integration by parts expresses the inner product
of two brackets through the Laplacian of a product of a form and a conjugate form. -/
namespace Klein.Bracket
open Finset Quad
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

/-- The operators on smooth functions of the frame bundle: raising, lowering and the
weight, and an invariant integral. -/
structure Operators (A : Type) [CommRing A] [StarRing A] [Algebra ℂ A] where
  R : Derivation ℂ A A
  L : Derivation ℂ A A
  H : Derivation ℂ A A
  I : A →ₗ[ℂ] ℂ
  star_R : ∀ f, star (R f) = L (star f)
  star_H : ∀ f, star (H f) = -H (star f)
  comm : ∀ f, L (R f) = R (L f)-(2:ℂ) • H f
  weight : ∀ f, H (R f) = R (H f)+R f
  int_R : ∀ f, I (R f) = 0
  int_L : ∀ f, I (L f) = 0

variable {A : Type} [CommRing A] [StarRing A] [Algebra ℂ A] {F : Operators A}
namespace Operators

omit [StarRing A] in
theorem dsmul (D : Derivation ℂ A A) (c : ℂ) (f : A) : D (c • f) = c • D f := D.toLinearMap.map_smul c f

/-- A holomorphic form. -/
structure Low (F : Operators A) (v : A) : Prop where
  low : F.L v = 0
  one : F.H v = v
/-- A conjugate holomorphic form. -/
structure High (F : Operators A) (w : A) : Prop where
  high : F.R w = 0
  one : F.H w = -w

theorem star_L (f : A) : star (F.L f) = F.R (star f) := by
  have := F.star_R (star f)
  rw [star_star] at this
  rw [←this,star_star]

theorem Low.star {v : A} (h : F.Low v) : F.High (star v) := by
  constructor
  · rw [←star_L,h.low,star_zero]
  · have := F.star_H v
    rw [h.one] at this
    exact neg_eq_iff_eq_neg.mp this.symm

/-- Repeated raising and lowering. -/
def up (F : Operators A) (p : ℕ) (f : A) : A := ((F.R : A →ₗ[ℂ] A)^p) f
def down (F : Operators A) (p : ℕ) (f : A) : A := ((F.L : A →ₗ[ℂ] A)^p) f

@[simp] theorem up_zero (f : A) : F.up 0 f = f := rfl
@[simp] theorem down_zero (f : A) : F.down 0 f = f := rfl
theorem up_succ (p : ℕ) (f : A) : F.up (p+1) f = F.R (F.up p f) := by
  unfold up; rw [pow_succ']; rfl
theorem down_succ (p : ℕ) (f : A) : F.down (p+1) f = F.L (F.down p f) := by
  unfold down; rw [pow_succ']; rfl
theorem down_succ' (p : ℕ) (f : A) : F.down (p+1) f = F.down p (F.L f) := by
  unfold down; rw [pow_succ]; rfl

theorem star_up (p : ℕ) (f : A) : star (F.up p f) = F.down p (star f) := by
  induction p with
  | zero => rfl
  | succ p ih => rw [up_succ,down_succ,F.star_R,ih]

section
variable {v w : A} (hv : F.Low v) (hw : F.High w)
include hv
theorem Low.weight (p : ℕ) : F.H (F.up p v) = ((p:ℂ)+1) • F.up p v := by
  induction p with
  | zero => simp [hv.one]
  | succ p ih =>
    rw [up_succ,F.weight,ih,dsmul]
    push_cast; module

/-- Lowering undoes raising. -/
theorem Low.lower (p : ℕ) : F.L (F.up (p+1) v) = (-(((p:ℂ)+1)*((p:ℂ)+2))) • F.up p v := by
  induction p with
  | zero => rw [up_succ,F.comm,up_zero,hv.low,map_zero,hv.one]; simp
  | succ p ih =>
    rw [up_succ (F := F) (p+1),F.comm,ih,dsmul,←up_succ,hv.weight]
    push_cast; module
end

section
variable {w : A} (hw : F.High w)
include hw
theorem High.raise (p : ℕ) : F.R (F.down (p+1) w) = (-(((p:ℂ)+1)*((p:ℂ)+2))) • F.down p w := by
  induction p with
  | zero =>
    have c := F.comm w
    rw [hw.high,map_zero,hw.one] at c
    rw [down_succ,down_zero]
    have : F.R (F.L w) = (2:ℂ) • -w := (sub_eq_zero.mp c.symm)
    rw [this]; simp
  | succ p ih =>
    have wt (p : ℕ) : F.H (F.down p w) = (-((p:ℂ)+1)) • F.down p w := by
      induction p with
      | zero => simp [hw.one]
      | succ p ih =>
        have hl : ∀ f, F.H (F.L f) = F.L (F.H f)-F.L f := by
          intro f
          have a := congrArg star (F.weight (star f))
          rw [star_add,F.star_H,F.star_R,F.star_R,star_star,F.star_H,star_star,map_neg] at a
          rw [neg_eq_iff_eq_neg.mp a]; abel
        rw [down_succ,hl,ih,dsmul]
        push_cast; module
    have c := F.comm (F.down (p+1) w)
    rw [ih,dsmul,←down_succ,wt] at c
    rw [down_succ (F := F) (p+1)]
    have : F.R (F.L (F.down (p+1) w)) = (-(((p:ℂ)+1)*((p:ℂ)+2))) • F.down (p+1) w+(2:ℂ) • (-(((p+1:ℕ):ℂ)+1)) • F.down (p+1) w := by
      rw [c]; abel
    rw [this]
    push_cast; module
end

/-! ### Spectral coefficients -/

/-- A real eigenfunction on the surface. -/
structure Mode (F : Operators A) (φ : A) (x : ℂ) : Prop where
  flat : F.H φ = 0
  eigen : F.L (F.R φ) = -(x • φ)

theorem one_mode : F.Mode 1 0 := by constructor <;> simp

theorem parts_R (f g : A) : F.I (F.R f*g) = -F.I (f*F.R g) := by
  have := F.int_R (f*g)
  rw [Derivation.leibniz,map_add] at this
  simp only [smul_eq_mul] at this
  rw [mul_comm g] at this
  linear_combination this
theorem parts_L (f g : A) : F.I (F.L f*g) = -F.I (f*F.L g) := by
  have := F.int_L (f*g)
  rw [Derivation.leibniz,map_add] at this
  simp only [smul_eq_mul] at this
  rw [mul_comm g] at this
  linear_combination this

theorem Mode.transfer {φ : A} {x : ℂ} (h : F.Mode φ x) (f : A) : F.I (F.L (F.R f)*φ) = -(x*F.I (f*φ)) := by
  rw [parts_L,parts_R,neg_neg]
  have : F.R (F.L φ) = -(x • φ) := by
    have c := F.comm φ
    rw [h.flat,smul_zero,sub_zero,h.eigen] at c
    exact c.symm
  rw [this,mul_neg,map_neg,mul_smul_comm,map_smul,smul_eq_mul]

/-- The products of derivatives. -/
def prod (F : Operators A) (v w : A) (p q : ℕ) : A := F.up p v*F.down q w

section
variable {v w φ : A} (hv : F.Low v) (hw : F.High w)
include hv
theorem prod_L (p q : ℕ) : F.L (F.prod v w (p+1) q) = (-(((p:ℂ)+1)*((p:ℂ)+2))) • F.prod v w p q+F.prod v w (p+1) (q+1) := by
  unfold prod
  rw [Derivation.leibniz,hv.lower,down_succ]
  simp only [smul_eq_mul,mul_smul_comm]
  rw [mul_comm (F.down q w)]; abel
theorem prod_L0 (q : ℕ) : F.L (F.prod v w 0 q) = F.prod v w 0 (q+1) := by
  unfold prod
  rw [Derivation.leibniz,down_succ,up_zero,hv.low]; simp
omit hv
include hw
theorem prod_R (p q : ℕ) : F.R (F.prod v w p (q+1)) = (-(((q:ℂ)+1)*((q:ℂ)+2))) • F.prod v w p q+F.prod v w (p+1) (q+1) := by
  unfold prod
  rw [Derivation.leibniz,hw.raise,up_succ]
  simp only [smul_eq_mul,mul_smul_comm]
  rw [mul_comm (F.down (q+1) w)]
theorem prod_R0 (p : ℕ) : F.R (F.prod v w p 0) = F.prod v w (p+1) 0 := by
  unfold prod
  rw [Derivation.leibniz,up_succ,down_zero,hw.high]; simp [mul_comm]

end

/-- The polynomials with `t (m+1) = (2 (m+1)² - x) t m - m² (m+1)² t (m-1)`, two at a time. -/
def steps : ℕ → Poly × Poly
  | 0 => ([1],[2,-1])
  | m+1 => ((steps m).2,plus (mul [2*((m:ℤ)+2)^2,-1] (steps m).2) (sc (-(((m:ℤ)+1)^2*((m:ℤ)+2)^2)) (steps m).1))

def twist : ℕ → ℕ → Poly
  | 0,q => (steps q).1
  | c+1,q => plus (twist c (q+1)) (sc (-(((q:ℤ)+c+1)*((q:ℤ)+c+2))) (twist c q))

section
variable {v w φ : A} {x : ℝ} (hv : F.Low v) (hw : F.High w) (hφ : F.Mode φ x)
include hv hw hφ

theorem steps_eq (m : ℕ) : F.I (F.prod v w m m*φ) = (ev (steps m).1 x : ℝ)*F.I (v*w*φ) ∧
    F.I (F.prod v w (m+1) (m+1)*φ) = (ev (steps m).2 x : ℝ)*F.I (v*w*φ) := by
  induction m with
  | zero =>
    constructor
    · simp [steps,ev,prod]
    · have a := hφ.transfer (F.prod v w 0 0)
      rw [prod_R0 hw,prod_L hv,add_mul,map_add,smul_mul_assoc,map_smul,smul_eq_mul] at a
      have p0 : F.prod v w 0 0 = v*w := rfl
      rw [p0] at a
      simp only [steps,ev]
      push_cast at a ⊢
      linear_combination a
  | succ m ih =>
    refine ⟨ih.2,?_⟩
    have a := hφ.transfer (F.prod v w (m+1) (m+1))
    rw [prod_R hw,map_add,dsmul,prod_L hv,prod_L hv,smul_add,smul_smul] at a
    simp only [add_mul,map_add,smul_mul_assoc,map_smul,smul_eq_mul] at a
    rw [ih.1,ih.2] at a
    simp only [steps,evalPlus,evalMul,evalSc,ev]
    push_cast at a ⊢
    linear_combination a

/-- The coefficients of the lowered products. -/
theorem twist_eq (c q : ℕ) : F.I (F.down c (F.prod v w (q+c) q)*φ) = (ev (twist c q) x : ℝ)*F.I (v*w*φ) := by
  induction c generalizing q with
  | zero => exact (steps_eq hv hw hφ q).1
  | succ c ih =>
    rw [down_succ',←add_assoc,prod_L hv]
    have a := ih q
    have b := ih (q+1)
    rw [show q+1+c = q+c+1 by omega] at b
    have k : F.down c ((-((((q+c:ℕ):ℂ)+1)*(((q+c:ℕ):ℂ)+2))) • F.prod v w (q+c) q+F.prod v w (q+c+1) (q+1)) =
        (-((((q+c:ℕ):ℂ)+1)*(((q+c:ℕ):ℂ)+2))) • F.down c (F.prod v w (q+c) q)+F.down c (F.prod v w (q+c+1) (q+1)) := by
      unfold down; rw [map_add,map_smul]
    rw [k,add_mul,map_add,smul_mul_assoc,map_smul,smul_eq_mul,a,b]
    simp only [twist,evalPlus,evalSc]
    push_cast; ring
end

/-! ### The bracket -/

def beta (i a : ℕ) : ℤ := (-1)^a*((i+1).choose a*(i+1).choose (i-a))

theorem beta_step {i a : ℕ} (h : a < i) : beta i (a+1)*(((a:ℤ)+1)*(a+2)) = -(beta i a*(((i:ℤ)-a)*(i-a+1))) := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_lt h
  unfold beta
  rw [show a+b+1-(a+1) = b by omega,show a+b+1-a = b+1 by omega]
  have p := Nat.choose_succ_right_eq (a+b+1+1) a
  have q := Nat.choose_succ_right_eq (a+b+1+1) b
  rw [show a+b+1+1-a = b+2 by omega] at p
  rw [show a+b+1+1-b = a+2 by omega] at q
  have p' : ((a+b+1+1).choose (a+1):ℤ)*(a+1) = (a+b+1+1).choose a*(b+2) := by exact_mod_cast p
  have q' : ((a+b+1+1).choose (b+1):ℤ)*(b+1) = (a+b+1+1).choose b*(a+2) := by exact_mod_cast q
  push_cast
  rw [pow_succ]
  linear_combination (-(-1)^a*((a+b+1+1).choose b:ℤ)*(a+2))*p'+((-1)^a*((a+b+1+1).choose a:ℤ)*(b+2))*q'

/-- The bracket of two conjugate forms. -/
def low (F : Operators A) (i : ℕ) (r l : A) : A := ∑ c ∈ range (i+1), (beta i c : ℂ) • (F.down c r*F.down (i-c) l)
/-- The bracket of two forms. -/
def high (F : Operators A) (i : ℕ) (u v : A) : A := ∑ c ∈ range (i+1), (beta i c : ℂ) • (F.up c u*F.up (i-c) v)

theorem star_high [StarModule ℂ A] (i : ℕ) (u v : A) : star (F.high i u v) = F.low i (star u) (star v) := by
  unfold high low
  rw [star_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [star_smul,star_mul',star_up,star_up]
  simp

theorem high_swap (i : ℕ) (u v : A) : F.high i v u = ((-1:ℂ)^i) • F.high i u v := by
  unfold high
  rw [←sum_range_reflect,smul_sum]
  refine sum_congr rfl fun c hc => ?_
  have ci : c ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hc)
  rw [show i+1-1-c = i-c by omega,show i-(i-c) = c by omega,smul_smul,mul_comm (F.up (i-c) v)]
  congr 1
  unfold beta
  rw [show i-(i-c) = c by omega]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ci
  rw [show c+d-c = d by omega,pow_add]
  have s : (-1:ℂ)^c*(-1)^c = 1 := by rw [←pow_add,←two_mul,pow_mul]; simp
  push_cast
  linear_combination (-(-1:ℂ)^d*((c+d+1).choose d)*((c+d+1).choose c))*s

theorem low_R {r l : A} (hr : F.High r) (hl : F.High l) (i : ℕ) : F.R (F.low i r l) = 0 := by
  cases i with
  | zero =>
    simp [low,Derivation.leibniz,hr.high,hl.high]
  | succ i =>
  unfold low
  rw [map_sum]
  have term (c : ℕ) (hc : c ∈ range (i+1+1)) : F.R ((beta (i+1) c : ℂ) • (F.down c r*F.down (i+1-c) l)) =
      (if c = 0 then 0 else ((beta (i+1) c:ℂ)*(-((c:ℂ)*(c+1)))) • (F.down (c-1) r*F.down (i+1-c) l))+
      (if c = i+1 then 0 else ((beta (i+1) c:ℂ)*(-((((i:ℂ)+1-c))*((i:ℂ)+1-c+1)))) • (F.down c r*F.down (i-c) l)) := by
    have ci : c ≤ i+1 := Nat.lt_succ_iff.mp (mem_range.mp hc)
    rw [dsmul,Derivation.leibniz,smul_add,add_comm]
    congr 1
    · cases c with
      | zero => simp [hr.high]
      | succ c =>
        rw [if_neg (Nat.succ_ne_zero c),hr.raise,Nat.add_sub_cancel]
        simp only [smul_eq_mul,mul_smul_comm,smul_smul]
        rw [mul_comm (F.down (i+1-(c+1)) l)]
        push_cast; ring_nf
    · split
      · subst c; simp [hl.high]
      · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show c ≤ i by omega)
        subst hd
        rw [show c+d+1-c = d+1 by omega,show c+d-c = d by omega,hl.raise]
        simp only [smul_eq_mul,mul_smul_comm,smul_smul]
        push_cast; ring_nf
  rw [sum_congr rfl term,sum_add_distrib,sum_range_succ' _ (i+1),sum_range_succ _ (i+1)]
  simp only [if_true,add_zero,Nat.succ_ne_zero,Nat.add_eq_zero,one_ne_zero,and_false,if_false]
  rw [←sum_add_distrib]
  refine sum_eq_zero fun c hc => ?_
  have ci : c < i+1 := mem_range.mp hc
  rw [if_neg ci.ne,Nat.add_sub_cancel,show i+1-(c+1) = i-c by omega,←add_smul]
  have b := beta_step ci
  have b' : (beta (i+1) (c+1):ℂ)*(((c:ℂ)+1)*(c+2)) = -((beta (i+1) c:ℂ)*((((i+1:ℕ):ℂ)-c)*((i+1:ℕ)-c+1))) := by exact_mod_cast b
  convert zero_smul ℂ _ using 2
  push_cast at b' ⊢
  linear_combination -b'

theorem shift_up {C : A} (hC : F.R C = 0) (u v : A) (a b : ℕ) : F.I (F.up a u*F.up b v*C) = (-1)^a*F.I (u*F.up (a+b) v*C) := by
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    rw [up_succ,mul_assoc,parts_R,Derivation.leibniz,hC]
    simp only [smul_eq_mul,mul_zero,zero_add]
    rw [←up_succ,mul_comm C,←mul_assoc,ih,show a+(b+1) = a+1+b by omega,pow_succ]
    ring

theorem shift_down (f g : A) (c : ℕ) : F.I (F.down c f*g) = (-1)^c*F.I (f*F.down c g) := by
  induction c generalizing g with
  | zero => simp
  | succ c ih => rw [down_succ,parts_L,ih,down_succ',pow_succ]; ring

theorem down_low {u : A} (hu : F.Low u) (r : A) (c : ℕ) : u*F.down c r = F.down c (u*r) := by
  induction c with
  | zero => rfl
  | succ c ih => rw [down_succ,down_succ,←ih,Derivation.leibniz,hu.low]; simp

def total (i : ℕ) : ℕ → ℤ
  | 0 => 0
  | a+1 => total i a+(-1)^a*beta i a

/-- The function paired with `u r̄`. -/
def paired (F : Operators A) (i : ℕ) (v l : A) : A := (total i (i+1) : ℂ) • ∑ c ∈ range (i+1), ((beta i c:ℂ)*(-1)^c) • F.down c (F.prod v l i (i-c))

theorem total_eq (i n : ℕ) : (total i n : ℂ) = ∑ a ∈ range n, (-1)^a*(beta i a:ℂ) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,sum_range_succ,←ih]; push_cast; ring

/-- The inner product of two brackets. -/
theorem inner_bracket {u v r l : A} (hu : F.Low u) (hr : F.High r) (hl : F.High l) (i : ℕ) :
    F.I (F.high i u v*F.low i r l) = F.I (u*r*F.paired i v l) := by
  have hC := low_R hr hl i
  have a : F.I (F.high i u v*F.low i r l) = (total i (i+1):ℂ)*F.I (u*F.up i v*F.low i r l) := by
    unfold high
    rw [sum_mul,map_sum,total_eq,sum_mul]
    refine sum_congr rfl fun c hc => ?_
    rw [smul_mul_assoc,map_smul,shift_up hC,show c+(i-c) = i by have := mem_range.mp hc; omega,smul_eq_mul]
    ring
  rw [a,paired,mul_smul_comm,map_smul,smul_eq_mul]
  congr 1
  rw [low,mul_sum,mul_sum,map_sum,map_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [mul_smul_comm,mul_smul_comm,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have e : u*F.up i v*(F.down c r*F.down (i-c) l) = F.down c (u*r)*F.prod v l i (i-c) := by
    rw [←down_low hu,prod]; ring
  rw [e,shift_down]; ring

/-- The polynomial of the bracket. -/
def gather (i : ℕ) : ℕ → Poly
  | 0 => List.replicate 21 0
  | c+1 => plus (gather i c) (sc (beta i c*(-1)^c) (twist c (i-c)))
def poly (i : ℕ) : Poly := sc (total i (i+1)) (gather i (i+1))

theorem paired_eq {v l φ : A} {x : ℝ} (hv : F.Low v) (hl : F.High l) (hφ : F.Mode φ x) (i : ℕ) :
    F.I (F.paired i v l*φ) = (ev (poly i) x : ℝ)*F.I (v*l*φ) := by
  have key (n : ℕ) (hn : n ≤ i+1) : F.I ((∑ c ∈ range n, ((beta i c:ℂ)*(-1)^c) • F.down c (F.prod v l i (i-c)))*φ) = (ev (gather i n) x:ℝ)*F.I (v*l*φ) := by
    induction n with
    | zero =>
      have z (n : ℕ) : ev (List.replicate n 0) x = 0 := by induction n <;> simp_all [List.replicate_succ,ev]
      simp only [gather,z]; simp
    | succ n ih =>
      have := twist_eq hv hl hφ n (i-n)
      rw [show i-n+n = i by omega] at this
      rw [sum_range_succ,add_mul,map_add,ih (by omega),smul_mul_assoc,map_smul,smul_eq_mul,this]
      simp only [gather,evalPlus,evalSc]
      push_cast; ring
  rw [paired,smul_mul_assoc,map_smul,smul_eq_mul,key _ le_rfl,poly,evalSc]
  push_cast; ring

theorem down_flat {f : A} {k : ℤ} (h : F.H f = (k:ℂ) • f) (c : ℕ) : F.H (F.down c f) = ((k-c:ℤ):ℂ) • F.down c f := by
  have hl : ∀ f, F.H (F.L f) = F.L (F.H f)-F.L f := by
    intro f
    have a := congrArg star (F.weight (star f))
    rw [star_add,F.star_H,F.star_R,F.star_R,star_star,F.star_H,star_star,map_neg] at a
    rw [neg_eq_iff_eq_neg.mp a]; abel
  induction c with
  | zero => simpa using h
  | succ c ih => rw [down_succ,hl,ih,dsmul]; push_cast; module

/-- The function paired with `u r̄` lives on the surface. -/
theorem paired_flat {v l : A} (hv : F.Low v) (hl : F.High l) (i : ℕ) : F.H (F.paired i v l) = 0 := by
  unfold paired
  rw [dsmul,map_sum,sum_eq_zero,smul_zero]
  intro c hc
  have ci : c ≤ i := Nat.lt_succ_iff.mp (mem_range.mp hc)
  rw [dsmul]
  have w := down_flat (F := F) (f := l) (k := -1) (by rw [hl.one]; simp) (i-c)
  have p : F.H (F.prod v l i (i-c)) = ((c:ℤ):ℂ) • F.prod v l i (i-c) := by
    rw [prod,Derivation.leibniz,w,hv.weight]
    simp only [smul_eq_mul,mul_smul_comm]
    rw [mul_comm (F.down (i-c) l),←add_smul]
    congr 1
    push_cast [Nat.cast_sub ci]; ring
  rw [down_flat p]; simp
end Operators
end
end Klein.Bracket
