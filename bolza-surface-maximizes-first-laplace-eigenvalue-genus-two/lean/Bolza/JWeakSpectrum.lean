import JWeak
import IJetMode

/-! # From the weak scalar equation to crossing of all orders

Apply the Hilbert basis expansion after moving every derivative onto
the smooth scalar test function. Only finitely many moments enter any
one bracket. Each mode retains its own place in the series, including
when several eigenvalues agree.
-/
namespace Bolza.Crossing.Moment.Ladder
open MeasureTheory Filter Topology Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 17000
variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {A : Ladder μ} {d : ℝ}

structure WeakSpectrum (A : Ladder μ) (d : ℝ) where
  σ : ℕ → ℝ
  ψ : ℕ → X → ℝ
  expansion : ∀ {f g : X → ℂ}, MemLp f 2 μ → MemLp g 2 μ →
    HasSum (fun i => entry μ f g (fun x => (ψ i x : ℂ))) (dot μ f g - entry μ f g 1)
  constant : A.Eigen 0 1
  linear : A.LinearLower
  eigen : ∀ k, A.WeakEigen (σ k) (fun x => (ψ k x : ℂ))
  first : σ 0 = d
  sorted : Monotone σ

variable [IsFiniteMeasure μ] (b : A.WeakSpectrum d) {f g : X → ℂ}

def weakMode (b : A.WeakSpectrum d) (k : ℕ) (x : X) : ℂ := b.ψ k x

include b in
theorem WeakSpectrum.parseval (hf : A.S 0 f) (hg : A.S 0 g) :
    HasSum (fun k => entry μ f g (weakMode b k)) (dot μ f g - entry μ f g 1) :=
  b.expansion (l2 hf) (l2 hg)

include b in
theorem WeakSpectrum.moments (hf : A.S 0 f) (hg : A.S 0 g) (n : ℕ) :
    HasSum (fun k => (product n (b.σ k) : ℂ) * entry μ f g (weakMode b k))
      (dot μ (A.tower f n) (A.tower g n) - (product n 0 : ℂ) * entry μ f g 1) := by
  have e := b.parseval (smooth_descend n (smooth_tower hf n)) hg
  rw [transfer hg _ (smooth_tower hf n),entry,b.constant.scalar hf,mul_assoc] at e
  apply e.congr_fun
  intro k
  unfold entry weakMode
  rw [(b.eigen k).scalar b.linear hf,mul_assoc]

theorem WeakSpectrum.real_moments (hf : A.S 0 f) (hg : A.S 0 g) (n : ℕ) :
    HasSum (fun k => product n (b.σ k) * (entry μ f g (weakMode b k)).re)
      ((dot μ (A.tower f n) (A.tower g n)).re - product n 0 * (entry μ f g 1).re) := by
  simpa only [Complex.reCLM_apply,Function.comp_def,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using
    (b.moments hf hg n).mapL Complex.reCLM

theorem WeakSpectrum.project (hf : A.S 0 f) (hg : A.S 0 g)
    {M : Table} (adj : Adjoint M)
    (value : ∀ n, (dot μ (A.tower f n) (A.tower g n)).re = diag M n) (i : ℕ) :
    HasSum (fun k => F i (b.σ k) * (entry μ f g (weakMode b k)).re)
      ((factor i / 2^i)^2 * pairing M i - (entry μ f g 1).re * F i 0) := by
  have e := hasSum_sum (s := range (i+1)) (fun m _ =>
    (b.real_moments hf hg m).mul_left (weight i m))
  simp only [value,mul_sub,sum_sub_distrib] at e
  rw [adj.project,expandF i 0,mul_comm (entry μ f g 1).re,sum_mul]
  simp only [← mul_assoc,product] at e
  apply e.congr_fun
  intro k
  rw [expandF,sum_mul]

#print axioms WeakSpectrum.project
end
end Bolza.Crossing.Moment.Ladder

namespace Bolza.Crossing.Moment
open MeasureTheory
noncomputable section
variable {Y : Geo.Quintic} {μ : Measure Y.Curve}
    (P : JetPair μ) {A : Ladder μ} (jet : ∀ a, A.Generated (V P a))

variable [IsFiniteMeasure μ] {gap : ℝ} (s : A.WeakSpectrum gap)
  (hw : ∀ n x, P.w n x = 1) (iso : Stereo.IsometricPair P)
include jet s hw in
theorem raw_crossing (i : ℕ) (a b c d : Fin 2) :
    HasSum (fun k => F i (s.σ k) * blockPair (block P (s.ψ k)) a b c d)
      (bracketPair P i a b c d - blockPair (block P 1) a b c d * F i 0) := by
  have v := A.jet_bounded P jet
  have e := s.project (A.smooth_product P jet a c) (A.smooth_product P jet d b)
    (A.adjoint_table P jet a b c d) (fun n => (A.diag_tower P jet a b c d n).symm) i
  have one := entry_block P a b c d 1
  simp only [Pi.one_apply,Complex.ofReal_one] at one
  rw [← one]
  rw [recover P v hw]
  apply e.congr_fun
  intro k
  rw [← entry_block]
  rfl

include jet s hw iso in
theorem weak_crossing (i : ℕ) (a b c d : Fin 2) :
    HasSum (fun k => F i (s.σ k) * blockPair (block P (s.ψ k)) a b c d)
      (bracketPair P i a b c d - constantPair a b c d * F i 0) := by
  have one := entry_block P a b c d 1
  simp only [Pi.one_apply,Complex.ofReal_one] at one
  have e : constantPair a b c d = blockPair (block P 1) a b c d :=
    (entry_unit P a b c d (dot_jet iso (A.jet_bounded P jet))).symm.trans one
  rw [e]
  exact raw_crossing P jet s hw i a b c d

def weak_fourPoint (div : Filter.Tendsto s.σ Filter.atTop Filter.atTop) : FourPoint P gap where
  σ := s.σ
  mult _ := 1
  ψ k _ := s.ψ k
  first := s.first
  sorted := s.sorted
  unbounded := div
  spectral i _ a b c d := by
    simpa only [Fin.sum_univ_one] using
      (weak_crossing P jet s hw iso i a b c d).tendsto_sum_nat

#print axioms raw_crossing
#print axioms weak_crossing
#print axioms weak_fourPoint
end
end Bolza.Crossing.Moment
