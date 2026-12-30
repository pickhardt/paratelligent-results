import KAnalyticTail
import ColumnRadial

/-! Analytic envelopes for the two reflected monomials in each mode.
Here z and w are the two analytic continuations, and d and e are the
corresponding tangent or normal velocities. They need not be conjugate
off the real segment. -/
namespace Klein.Column
open Finset Metric
noncomputable section
set_option maxHeartbeats 2000000

namespace EdgeAnalytic
variable {f g : ℂ → ℂ} {M N : ℝ}

theorem weaken (hf : EdgeAnalytic f M) (h : M ≤ N) : EdgeAnalytic f N :=
  ⟨hf.diff,fun z hz => (hf.bound z hz).trans h⟩

theorem constant {c : ℂ} (h : ‖c‖ ≤ M) : EdgeAnalytic (fun _ => c) M :=
  ⟨differentiableOn_const _,fun _ _ => h⟩

theorem plus (hf : EdgeAnalytic f M) (hg : EdgeAnalytic g N) :
    EdgeAnalytic (fun z => f z + g z) (M+N) :=
  ⟨hf.diff.add hg.diff, fun z hz => (norm_add_le _ _).trans (add_le_add
    (hf.bound z hz) (hg.bound z hz))⟩

theorem times (hf : EdgeAnalytic f M) (hg : EdgeAnalytic g N) :
    EdgeAnalytic (fun z => f z * g z) (M*N) := by
  refine ⟨hf.diff.mul hg.diff,fun z hz => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hf.bound z hz) (hg.bound z hz) (norm_nonneg _)
    ((norm_nonneg _).trans (hf.bound z hz))

theorem power (hf : EdgeAnalytic f 1) (p : ℕ) :
    EdgeAnalytic (fun z => f z ^ p) 1 := by
  refine ⟨hf.diff.pow _,fun z hz => ?_⟩
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hf.bound z hz)

theorem finite {n : ℕ} {a : ℕ → ℂ → ℂ}
    (h : ∀ i < n, EdgeAnalytic (a i) M) :
    EdgeAnalytic (fun z => ∑ i ∈ range n, a i z) (n*M) := by
  refine ⟨DifferentiableOn.sum (fun i hi => (h i (mem_range.mp hi)).diff),fun z hz => ?_⟩
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum fun i hi => (h i (mem_range.mp hi)).bound z hz).trans
  simp
end EdgeAnalytic

def exactAmplitude (i : ℕ) : ℂ := ⟨(amp i).1 / (D:ℝ), (amp i).2 / (D:ℝ)⟩

theorem amplitude_norm (i : ℕ) : ‖exactAmplitude i‖ = magnitude i := by
  simp only [Complex.norm_def,Complex.normSq_apply,exactAmplitude,magnitude,sq]

theorem phased_norm (i : ℕ) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖exactAmplitude i * u‖ ≤ magnitude i := by
  rw [norm_mul,← amplitude_norm]
  exact mul_le_of_le_one_right (norm_nonneg _) hu

structure Slice where
  z : ℂ → ℂ
  w : ℂ → ℂ
  d : ℂ → ℂ
  e : ℂ → ℂ
  hz : EdgeAnalytic z 1
  hw : EdgeAnalytic w 1
  hd : EdgeAnalytic d 2
  he : EdgeAnalytic e 2

namespace Slice
def flip (s : Slice) : Slice := ⟨s.w,s.z,s.e,s.d,s.hw,s.hz,s.he,s.hd⟩

def monomial (s : Slice) (deriv : Bool) (p q : ℕ) (y : ℂ) : ℂ :=
  if deriv then
    ((p:ℂ) * s.d y * s.z y^(p-1)) * s.w y^q +
      ((q:ℂ) * s.e y * s.w y^(q-1)) * s.z y^p
  else s.z y^p * s.w y^q

theorem mono_bound (s : Slice) (deriv : Bool) (p q : ℕ) (hp : p+q ≤ 168) :
    EdgeAnalytic (s.monomial deriv p q) 336 := by
  have a (n : ℕ) : EdgeAnalytic (fun _ => (n:ℂ)) (n:ℝ) :=
    EdgeAnalytic.constant (by simp)
  cases deriv with
  | false => exact ((s.hz.power p).times (s.hw.power q)).weaken (by norm_num)
  | true =>
    have b := (((a p).times s.hd).times (s.hz.power (p-1))).times (s.hw.power q)
    have c := (((a q).times s.he).times (s.hw.power (q-1))).times (s.hz.power p)
    apply (b.plus c).weaken
    have n : (p:ℝ)+q ≤ 168 := by exact_mod_cast hp
    linarith

def modePair (s : Slice) (deriv : Bool) (a b : ℕ → ℂ) (i j : ℕ) (y : ℂ) :=
  (coeff (freq i) j:ℂ) *
    (a i * s.monomial deriv (freq i+j) j y +
      b i * s.flip.monomial deriv (freq i+j) j y)

def component (s : Slice) (deriv : Bool) (a b : ℕ → ℂ) (y : ℂ) :=
  ∑ i ∈ range 79, ∑ j ∈ range 51, s.modePair deriv a b i j y

theorem component_bound (s : Slice) (deriv : Bool) {a b : ℕ → ℂ}
    (ha : ∀ i < 79, ‖a i‖ ≤ magnitude i)
    (hb : ∀ i < 79, ‖b i‖ ≤ magnitude i) :
    EdgeAnalytic (s.component deriv a b) (10^10) := by
  have h (i : ℕ) (hi : i < 79) (j : ℕ) (hj : j < 51) :
      EdgeAnalytic (s.modePair deriv a b i j) (100 * (20*336+20*336)) := by
    obtain ⟨u,v,w,t⟩ := bounds i hi
    have degree : freq i + j + j ≤ 168 := by omega
    have c : ‖(coeff (freq i) j:ℂ)‖ ≤ 100 := by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact t j (by omega)
    have l := (EdgeAnalytic.constant ((ha i hi).trans (u.trans v))).times
      (s.mono_bound deriv _ _ degree)
    have r := (EdgeAnalytic.constant ((hb i hi).trans (u.trans v))).times
      (s.flip.mono_bound deriv _ _ degree)
    exact (EdgeAnalytic.constant c).times (l.plus r)
  exact (EdgeAnalytic.finite fun i hi => EdgeAnalytic.finite (h i hi)).weaken (by norm_num)
theorem factor_bound (s : Slice) {speed : ℂ} (h : ‖speed‖ ≤ 1) :
    EdgeAnalytic (fun y => (speed/2) * (1 - s.z y * s.w y)) 1 := by
  have a : ‖speed/2‖ ≤ 1/2 := by
    rw [norm_div,Complex.norm_two]
    exact div_le_div_of_nonneg_right h (by norm_num)
  have b := s.hz.times s.hw
  have c : EdgeAnalytic (fun z => 1 - s.z z * s.w z) 2 := by
    refine ⟨(differentiableOn_const _).sub b.diff,fun z hz => ?_⟩
    apply (norm_sub_le _ _).trans
    rw [norm_one]
    linarith only [b.bound z hz]
  exact ((EdgeAnalytic.constant a).times c).weaken (by norm_num)
end Slice

theorem jump_envelope {f g : ℂ → ℂ} {c : ℂ}
    (hf : EdgeAnalytic f (10^10)) (hg : EdgeAnalytic g (10^10)) (hc : ‖c‖ ≤ 1) :
    EdgeAnalytic (fun z => f z + c * g z) (2*10^10) :=
  (hf.plus ((EdgeAnalytic.constant hc).times hg)).weaken (by norm_num)

theorem matrix_envelope {f g h k w : ℂ → ℂ} (hf : EdgeAnalytic f (10^10))
    (hg : EdgeAnalytic g (10^10)) (hh : EdgeAnalytic h (10^10))
    (hk : EdgeAnalytic k (10^10)) (hw : EdgeAnalytic w 1) :
    EdgeAnalytic (fun z => w z * (f z * g z + h z * k z)) (10^21) :=
  (hw.times ((hf.times hg).plus (hh.times hk))).weaken (by norm_num)

#print axioms Slice.component_bound
end
end Klein.Column
