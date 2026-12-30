import IScalarSpectral

/-! # Scalar moments by duality

Only the smooth test section is differentiated repeatedly. Commuting
one raising operator past n lowerings and then lowering once more gives
the scalar Laplacian plus n(n+1). The spectral mode enters only through
the weak scalar eigenvalue equation.
-/
namespace Bolza.Crossing.Moment.Ladder
open MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 17000

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {A : Ladder μ} {f g : X → ℂ} {t : ℝ}

def WeakEigen (A : Ladder μ) (t : ℝ) (g : X → ℂ) :=
  MemLp g 2 μ ∧ ∀ f, A.S 0 f →
    dot μ (A.L 1 (A.R 0 f)) g = (t:ℂ) * dot μ f g

structure LinearLower (A : Ladder μ) : Prop where
  sum : ∀ n f g, A.S n f → A.S n g → A.S n (f+g)
  real : ∀ n f (r : ℝ), A.S n f → A.S n (r • f)
  lower_add : ∀ n f g, A.S (n+1) f → A.S (n+1) g →
    A.L (n+1) (f+g) = A.L (n+1) f + A.L (n+1) g
  lower_scale : ∀ n f (r : ℝ), A.S (n+1) f → A.L (n+1) (r • f) = r • A.L (n+1) f

namespace LinearLower
variable (e : LinearLower A)
include e

theorem descend_sum (n : ℕ) (hf : A.S n f) (hg : A.S n g) :
    A.descend n (f+g) = A.descend n f + A.descend n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [descend,e.lower_add n _ _ hf hg,ih (A.low _ _ hf) (A.low _ _ hg)]
    rfl

theorem descend_scale (n : ℕ) (hf : A.S n f) (r : ℝ) :
    A.descend n (r • f) = r • A.descend n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [descend,e.lower_scale n _ _ hf,ih (A.low _ _ hf)]
    rfl

theorem descend_R (n : ℕ) (hf : A.S n f) :
    A.descend (n+1) (A.R n f) =
      A.L 1 (A.R 0 (A.descend n f)) + down n • A.descend n f := by
  induction n generalizing f with
  | zero => simp [descend,down]
  | succ n ih =>
    rw [descend,A.comm n _ hf,e.descend_sum _ (A.up _ _ (A.low _ _ hf)) (e.real _ _ _ hf),
      e.descend_scale _ hf, ih (A.low _ _ hf),← descend,add_assoc,← add_smul]
    have coef : down n + 2*((n:ℝ)+1) = down (n+1) := by
      unfold down
      push_cast
      ring
    rw [coef]
end LinearLower

private theorem int_dot {u v : X → ℂ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => u x * star (v x)) μ := by
  have vs : MemLp (fun x => star (v x)) 2 μ := by
    refine hv.norm.mono' (continuous_star.comp_aestronglyMeasurable hv.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_star]
  exact hu.integrable_mul vs

private theorem dot_add_scale {u v : X → ℂ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (hg : MemLp g 2 μ) (r : ℝ) :
    dot μ (u + r • v) g = dot μ u g + (r:ℂ) * dot μ v g := by
  simp only [dot,Pi.add_apply,Pi.smul_apply,Complex.real_smul,add_mul,mul_assoc]
  rw [integral_add (int_dot hu hg) ((int_dot hv hg).const_mul _),integral_const_mul]

variable [IsFiniteMeasure μ]

theorem WeakEigen.scalar (h : A.WeakEigen t g) (e : LinearLower A)
    (hf : A.S 0 f) (n : ℕ) :
    dot μ (A.descend n (A.tower f n)) g = (product n t : ℂ) * dot μ f g := by
  induction n with
  | zero => simp [tower,descend,product]
  | succ n ih =>
    have ht := smooth_tower hf n
    have hd := smooth_descend n ht
    rw [tower,e.descend_R n ht,dot_add_scale (l2 (A.low _ _ (A.up _ _ hd))) (l2 hd) h.1,
      h.2 _ hd,ih]
    unfold product
    rw [Finset.prod_range_succ,Complex.ofReal_mul]
    simp only [node,down,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast,
      Complex.ofReal_one]
    ring

#print axioms LinearLower.descend_R
#print axioms WeakEigen.scalar
end
end Bolza.Crossing.Moment.Ladder
