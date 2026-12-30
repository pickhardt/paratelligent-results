import QuadIdentity
import QuadFourierRows
import SysTube
import QuadHermite
import QuadTail
import QuadPoints
import varianceQ
import varianceT
import firstQ
import firstT
import Cubic
import Third
import Low
import High
import Cluster
import Frame
namespace Klein
open Finset Signs
set_option maxHeartbeats 1500000

/-- The eight tests used before the trace formula. Their interpretation as
crossing functionals requires the external change of polynomial basis. -/
def CrossingSigns : Prop :=
  Good varianceQ ∧ Good varianceT ∧ Good firstQ ∧ Good firstT ∧
  Good Cubic ∧ Good Third ∧ Good Low ∧ Good High

theorem crossingSigns : CrossingSigns :=
  ⟨varianceQ_sign,varianceT_sign,firstQ_sign,firstT_sign,
   Cubic_sign,Third_sign,Low_sign,High_sign⟩

open Quad
/-- The iterates with multiplicity at least two. The factor 1/k
undoes the k included by evaluation of the primitive weight at kℓ. -/
noncomputable def iterates (l : ℕ → ℝ) (w : ℝ → ℝ) (p : ℕ × ℕ) : ℝ :=
  w (((p.2:ℝ)+2)*l p.1) / ((p.2:ℝ)+2)

/-- The Selberg formula with its convergence hypotheses. Primitive
lengths are unoriented and the positive spectrum is indexed from zero. -/
structure Selberg (lam l : ℕ → ℝ) (u w : ℝ → ℝ) (I : ℝ) : Prop where
  spectrum : Summable (fun i => u (lam i))
  primitive : Summable (fun i => w (l i))
  repeats : Summable (iterates l w)
  identity : u 0 + (∑' i, u (lam i)) - I =
    (∑' i, w (l i)) + ∑' p, iterates l w p

/-- With the standard 1/(2π) convention for the Fourier transform. -/
noncomputable def geometric (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((↑(t / (2*Real.pi*Real.sinh (t/2))) : ℂ) *
    (∫ x : ℝ, Complex.exp (-Complex.I*t*x) * (u (x^2+1/4) : ℂ))).re

noncomputable def diagonal (u : ℝ → ℝ) : ℝ :=
  4 * ∫ x in Set.Ioi (0:ℝ), x * u (x^2+1/4) * Real.tanh (Real.pi*x)

/-- The only trace theorem required. The inputs are arbitrary even polynomial
times Gaussian test functions in the fixed scaling of this paper. -/
def TraceFormula (lam l : ℕ → ℝ) : Prop :=
  ∀ (p : Poly) (D : ℤ), 0 < D →
    Selberg lam l (spectral p D) (geometric (spectral p D)) (diagonal (spectral p D))

theorem specializeTrace {lam l : ℕ → ℝ} (f : TraceFormula lam l) {p g : Poly} {D d : ℤ}
    (hd : 0 < D) (fourier : ∀ t : ℝ,
      (weight g d t : ℂ) = (↑(t / (2*Real.pi*Real.sinh (t/2))) : ℂ) *
      (∫ x : ℝ, Complex.exp (-Complex.I*t*x) * (spectral p D (x^2+1/4) : ℂ))) :
    Selberg lam l (spectral p D) (weight g d) (2.56 * integral p D) := by
  have eq : geometric (spectral p D) = weight g d := by
    funext t
    unfold geometric
    rw [← fourier t,Complex.ofReal_re]
  rw [← eq,identity_term]
  exact f p D hd

structure Tests (lam l : ℕ → ℝ) where
  sorted : Monotone l
  ordered : Monotone lam
  tube : Sys.Tube (lam 0) (l 0)
  N : ℕ
  enough : 19 ≤ N
  last : 4.19 ≤ l N
  formula : TraceFormula lam l

variable {lam l : ℕ → ℝ} {u w : ℝ → ℝ} {I r : ℝ}

theorem Tests.sys (a : Tests lam l) (h : ClusterData lam) : ∀ i, 3.92932 < l i :=
  Sys.lower a.tube a.sorted (h.gap 0 (by decide))

/-- These facts are proved for the three concrete tests below. -/
structure WeightBounds (w : ℝ → ℝ) (r : ℝ) : Prop where
  cutoff : r ≤ 4.19
  start : w 3.92932 ≤ 1
  past : ∀ x, r ≤ x → w x ≤ 0
  decrease : ∀ {x y}, 3.92932 ≤ x → x ≤ y → y ≤ r → 0 < w y → w y ≤ w x

theorem WeightBounds.atMost (a : WeightBounds w r) {x y v : ℝ}
    (hx : 3.92932 ≤ x) (hy : x ≤ y) (hv : 0 ≤ v) (base : w x ≤ v) : w y ≤ v := by
  rcases le_total r y with e | e
  · exact (a.past y e).trans hv
  rcases le_or_gt (w y) 0 with s | s
  · exact s.trans hv
  exact (a.decrease hx hy e s).trans base

theorem Selberg.truncate (a : Selberg lam l u w (2.56*I)) (t : Tests lam l)
    (h : ClusterData lam) (b : WeightBounds w r)
    (pos : ∀ x, G ≤ x → 0 ≤ u x) :
    u 0 + (∑ i ∈ range 8, u (lam i)) - 2.56*I ≤ ∑ i ∈ range t.N, w (l i) := by
  have h1 : 0 ≤ ∑' i : ℕ, u (lam (i+8)) := by
    apply tsum_nonneg
    intro i
    exact pos _ ((h.gap 0 (by decide)).trans (t.ordered (Nat.zero_le _)))
  have h2 : (∑' i : ℕ, w (l (i+t.N))) ≤ 0 := by
    apply tsum_nonpos
    intro i
    exact b.past _ (b.cutoff.trans (t.last.trans (t.sorted (Nat.le_add_left _ _))))
  have h3 : (∑' p, iterates l w p) ≤ 0 := by
    apply tsum_nonpos
    intro p
    unfold iterates
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    apply b.past
    have nn : 0 ≤ (p.2:ℝ)*l p.1 :=
      mul_nonneg (by positivity) (by linarith [t.sys h p.1])
    linarith only [t.sys h p.1,nn,b.cutoff]
  have e := a.identity
  rw [← a.spectrum.sum_add_tsum_nat_add 8, ← a.primitive.sum_add_tsum_nat_add t.N] at e
  linarith only [e,h1,h2,h3]

def Selberg.row (a : Selberg lam l u w (2.56*I)) (t : Tests lam l) (h : ClusterData lam)
    (b : WeightBounds w r) (pos : ∀ x, G ≤ x → 0 ≤ u x)
    {z g c m : ℝ} (hc : 0 ≤ c) (zero : z ≤ u 0)
    (lower : ∀ x, G ≤ x → x ≤ G+0.0142 → g-c*(x-G) ≤ u x)
    (bound : I ≤ m) (target : ℝ) (numeric : target < z+8*g-0.0142*c-2.56*m) :
    Row l r target where
  w i := w (l i)
  N := t.N
  enough := t.enough
  cap i := b.atMost le_rfl (t.sys h i).le (by norm_num) b.start
  tail _ e := b.past _ e
  lower := by
    have small := cluster h
    have s : (∑ i ∈ range 8, (g - c*(lam i-G))) ≤ ∑ i ∈ range 8, u (lam i) := by
      apply sum_le_sum
      intro i hi
      apply lower _ (h.gap i (mem_range.mp hi))
      have q : lam i-G ≤ excess lam :=
        single_le_sum (f := fun j => lam j-G)
          (fun j hj => sub_nonneg.mpr (h.gap j (mem_range.mp hj))) hi
      linarith
    rw [sum_sub_distrib,scaleSum,sum_const,card_range,nsmul_eq_mul] at s
    norm_num at s
    unfold excess at small
    norm_num at small
    linarith only [a.truncate t h b pos,zero,bound,s,numeric,mul_le_mul_of_nonneg_left small.le hc]

theorem wt409 : WeightBounds (weight g409 gD409) 4.09 :=
  ⟨by norm_num,start409,past409,decrease409⟩
theorem wt412 : WeightBounds (weight g412 gD412) 4.12 :=
  ⟨by norm_num,start412,past412,decrease412⟩
theorem wt419 : WeightBounds (weight g419 gD419) 4.19 :=
  ⟨le_rfl,start419,past419,decrease419⟩

noncomputable def rowsOfTests (a : Tests lam l) (h : ClusterData lam) : Rows l where
  sorted := a.sorted
  a := (specializeTrace a.formula (D:=D409) (by decide) fourier409).row a h wt409 positive409 (c:=169) (by norm_num) zero409 lower409 int409 16.51 (by norm_num)
  b := (specializeTrace a.formula (D:=D412) (by decide) fourier412).row a h wt412 positive412 (c:=143) (by norm_num) zero412 lower412 int412 17.15 (by norm_num)
  c := (specializeTrace a.formula (D:=D419) (by decide) fourier419).row a h wt419 positive419 (c:=105) (by norm_num) zero419 lower419 int419 18.09 (by norm_num)
  a400 _ e := wt409.atMost (by norm_num) e (by norm_num) Quad.a400
  a404 _ e := wt409.atMost (by norm_num) e (by norm_num) Quad.a404
  b400 _ e := wt412.atMost (by norm_num) e (by norm_num) Quad.b400
  b408 _ e := wt412.atMost (by norm_num) e (by norm_num) Quad.b408

#print axioms crossingSigns
#print axioms rowsOfTests
end Klein
