import ClusterScalarWeights
import Third

/-! # The scalar channels and the common spectral budget

The crossing inputs are the two integrated identities, together with the
zeroth, first and third extraction equations. The T integral is split at
2.698 so that the high-frequency term used in the budget is literally the
same term as in the variance identity. -/

namespace Klein
open Signs
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

namespace Scalar

def cutoff : ℝ := 2.6779329066

def Positive (g : ℝ) (I : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ f, (∀ x, g ≤ x → 0 ≤ f x) → 0 ≤ I f

def poly (u : List ℤ) (m : ℤ) (x : ℝ) := (m:ℝ)*ev u (x-cutoff) 1

theorem integrated {I : (ℝ → ℝ) → ℝ} {u : List ℤ} {m : ℤ} {g : ℝ}
    (hi : Positive g I) (hg : cutoff ≤ g) (hu : Good u) (hm : 0 ≤ m) :
    0 ≤ I (poly u m) := by
  apply hi
  intro x hx
  exact mul_nonneg (by exact_mod_cast hm : (0:ℝ) ≤ m)
    (hu _ _ (sub_nonneg.mpr (hg.trans hx)) zero_le_one)

/-- The initial sign is +1. With the common scaling used in the data,
the coefficient in front of Hᵢ is −(3+ε)qᵢ−3εtᵢ, where ε = (−1)ⁱ. -/
def channel : List ℤ → List ℤ → ℤ → List ℤ
  | q::qs, t::ts, ε => (-(3+ε)*q-3*ε*t) :: channel qs ts (-ε)
  | _, _, _ => []

def Weights.coeffs (w : Weights) := channel w.q w.t 1
def Weights.c0 (w : Weights) := w.coeffs.headD 0
def Weights.c1 (w : Weights) := w.coeffs.tail.headD 0
def Weights.rest (w : Weights) := w.coeffs.tail.tail

def hol : List ℤ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | a::p, H => (a:ℝ)*H 0 + hol p (fun i => H (i+1))

theorem hol_nonneg {H : ℕ → ℝ} {p : List ℤ} (hc : ready p = true)
    (h : ∀ i, 0 ≤ H i) : 0 ≤ hol p H := by
  induction p generalizing H with
  | nil => exact le_rfl
  | cons a p ih =>
    simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at hc
    exact add_nonneg (mul_nonneg (by exact_mod_cast hc.1 : (0:ℝ) ≤ a) (h 0))
      (ih hc.2 fun i => h (i+1))

/-- H indexes the remaining channels starting at i = 2. Q is the scalar
functional and L,U are the traceless functionals below and above 2.698. -/
def Identity (h0 h1 : ℝ) (H : ℕ → ℝ) (Q L U : (ℝ → ℝ) → ℝ)
    (w : Weights) (q t : List ℤ) : Prop :=
  (w.constant:ℝ) + Q (poly q w.qm) + L (poly t w.tm) + U (poly t w.tm) +
    (w.c0:ℝ)*h0 + (w.c1:ℝ)*h1 + hol w.rest H = 0

theorem Identity.retain {h0 h1 : ℝ} {H : ℕ → ℝ} {Q L U : (ℝ → ℝ) → ℝ}
    {w : Weights} {q t : List ℤ} (id : Identity h0 h1 H Q L U w q t)
    (hp : ∀ i, 0 ≤ H i) (hq : Positive cutoff Q) (hl : Positive cutoff L)
    (hu : Positive 2.698 U) (sq : Good q) (st : Good t)
    (mq : 0 ≤ w.qm) (mt : 0 ≤ w.tm) (rest : ready w.rest = true) :
    0 ≤ U (poly t w.tm) ∧
    (w.constant:ℝ) + (w.c0:ℝ)*h0 + (w.c1:ℝ)*h1 + U (poly t w.tm) ≤ 0 := by
  refine ⟨integrated hu (by norm_num [cutoff]) st mt,?_⟩
  unfold Identity at id
  linarith only [id,integrated hq le_rfl sq mq,integrated hl le_rfl st mt,hol_nonneg rest hp]

def allowance : ℝ := -(variance.constant:ℝ) - (variance.c0:ℝ)*(3/4)

def F3 (x : ℝ) := 2/7 - 13*x/21 + 5*x^2/18 - x^3/36

theorem thirdSign (t : Good Third) {x : ℝ} (hx : cutoff ≤ x) : 0 ≤ 1-F3 x := by
  have h := t (x-cutoff) 1 (sub_nonneg.mpr hx) zero_le_one
  norm_num [ev, Third, cutoff] at h
  unfold F3
  linarith only [h]

end Scalar

open Scalar

/-- The analytic bridge includes the change of extraction basis in
cluster_scalar.py. Polynomial signs and the numerical conclusions of
the two witnesses are not structure fields. -/
structure ScalarData (h0 h1 h3 b : ℝ) where
  H : ℕ → ℝ
  Q : (ℝ → ℝ) → ℝ
  L : (ℝ → ℝ) → ℝ
  U : (ℝ → ℝ) → ℝ
  holomorphic : ∀ i, 0 ≤ H i
  channel1 : 0 ≤ h1
  channel3 : H 1 = h3
  scalar : Positive cutoff Q
  low : Positive cutoff L
  high : Positive 2.698 U
  mass : Q (fun _ => 1) = 4*h0/3 - 1
  firstMoment : Q (fun x => x-1) = 1-2*h1/3
  thirdMoment : Q (fun x => 1-F3 x) = (4*h0/3-1) + 2/7 - 2*h3/3
  varianceIdentity : Identity h0 h1 H Q L U variance varianceQ varianceT
  firstIdentity : Identity h0 h1 H Q L U first firstQ firstT
  fraction : b * allowance = U (poly varianceT variance.tm)

namespace ScalarData

variable {h0 h1 h3 b : ℝ} (a : ScalarData h0 h1 h3 b)
include a

theorem h0lower : 3/4 ≤ h0 := by
  have h := a.scalar (fun _ => 1) (fun _ _ => zero_le_one)
  linarith only [a.mass,h]

theorem h1upper : h1 ≤ 1.5 := by
  have h := a.scalar (fun x => x-1) (fun _ hx => sub_nonneg.mpr
    ((show 1 ≤ cutoff by norm_num [cutoff]).trans hx))
  linarith only [a.firstMoment,h]

theorem third (t : Good Third) : 2*h3 ≤ 3*(2/7 + (4*h0/3-1)) := by
  have h := a.scalar (fun x => 1-F3 x) (fun _ hx => thirdSign t hx)
  linarith only [a.thirdMoment,h]

/-- Normalize the low and high pieces of the same T integral. -/
theorem funds (q : Good varianceQ) (t : Good varianceT) :
    0 < allowance ∧ 0 ≤ b ∧ a.L (poly varianceT variance.tm) / allowance ≤ 1-b := by
  have den : 0 < allowance := by
    norm_num [allowance,Weights.c0,Weights.coeffs,variance,channel]
  have qpos := integrated a.scalar le_rfl q (show 0 ≤ variance.qm by decide)
  have upos := integrated a.high (by norm_num [cutoff]) t (show 0 ≤ variance.tm by decide)
  have v0 : (0:ℝ) ≤ variance.c0 := by exact_mod_cast (by decide +kernel : 0 ≤ variance.c0)
  have v1 : (0:ℝ) ≤ variance.c1 := by exact_mod_cast (by decide +kernel : 0 ≤ variance.c1)
  have tail := hol_nonneg (show ready variance.rest = true by decide +kernel) a.holomorphic
  have identity := a.varianceIdentity
  unfold Identity at identity
  refine ⟨den,?_,?_⟩
  · apply le_of_mul_le_mul_right _ den
    rw [zero_mul,a.fraction]
    exact upos
  · apply (div_le_iff₀ den).mpr
    rw [sub_mul,a.fraction,one_mul]
    unfold allowance
    linarith only [identity,qpos,tail,mul_nonneg v1 a.channel1,
      mul_le_mul_of_nonneg_left a.h0lower v0]

theorem bounds (q : Good varianceQ) (t : Good varianceT)
    (q' : Good firstQ) (t' : Good firstT) : h0 < 0.750064 ∧ 1.49918 < h1 ∧ b ≤ 1 := by
  obtain ⟨non,ineq⟩ := a.varianceIdentity.retain a.holomorphic a.scalar a.low a.high q t
    (by decide) (by decide) (by decide +kernel)
  obtain ⟨non',ineq'⟩ := a.firstIdentity.retain a.holomorphic a.scalar a.low a.high q' t'
    (by decide) (by decide) (by decide +kernel)
  have v0 : (0:ℝ) < variance.c0 := by exact_mod_cast (by decide +kernel : 0 < variance.c0)
  have v1 : (0:ℝ) ≤ variance.c1 := by exact_mod_cast (by decide +kernel : 0 ≤ variance.c1)
  have f0 : (0:ℝ) ≤ first.c0 := by exact_mod_cast (by decide +kernel : 0 ≤ first.c0)
  have f1 : (first.c1:ℝ) < 0 := by exact_mod_cast (by decide +kernel : first.c1 < 0)
  have margin : 0 < (variance.constant:ℝ) + (variance.c0:ℝ)*0.750064 := by
    norm_num [Weights.c0,Weights.coeffs,variance,channel]
  have margin' : 0 < (first.constant:ℝ) + (first.c1:ℝ)*1.49918 := by
    norm_num [Weights.c1,Weights.coeffs,first,channel]
  have term := mul_nonneg v1 a.channel1
  refine ⟨?_,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ v0.le
    linarith only [ineq,non,margin,term]
  · have lo : 0 ≤ h0 := by linarith only [a.h0lower]
    apply lt_of_mul_lt_mul_left _ (neg_nonneg.mpr f1.le)
    linarith only [ineq',non',margin',mul_nonneg f0 lo]
  · obtain ⟨den,_,lo⟩ := a.funds q t
    have pos := integrated a.low le_rfl t (show 0 ≤ variance.tm by decide)
    linarith only [lo,div_nonneg pos den.le]

end ScalarData
end
end Klein

#print axioms Klein.ScalarData.funds
#print axioms Klein.ScalarData.bounds
#print axioms Klein.ScalarData.third
#print axioms Klein.ScalarData.h1upper
