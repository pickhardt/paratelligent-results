import JCBudget
import GLCenter

/-! # Summing two scalar tests in each complex direction -/
namespace Klein.Stability.ComplexTest
open Finset MeasureTheory
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 25000

variable {S : Type} [MeasurableSpace S] {μ : Measure S} {t g eig : ℝ}
  {m v : S → ℂ} {u f : S → ℝ}

theorem remainder (row : Row μ g eig m u f v) (w : Weight μ m t)
    (ua : ∀ᵐ x ∂μ, 1 ≤ u x) (ht : 0 < t) (hu : t ≤ 0.065)
    (pos : 0 ≤ g - loss t) (top : g - loss t ≤ 2.69) (reject : g - eig ≤ loss t) :
    0 ≤ stress μ m v +
      (2/(1-0.51*t)*moment μ m v + 2.69/(1-(0.51*t)^2)*moment μ m f + loss t*base μ f) := by
  have hk : 0.51*t < 1 := by linarith
  have h₂ : 0 < 1-(0.51*t)^2 := by linarith only [pow_le_pow_left₀ ht.le hu 2]
  have h := row.bound w.bounded hk ua pos (by linarith only [reject])
  have p : 0 ≤ moment μ m f := integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have cmp := mul_le_mul_of_nonneg_right top (mul_nonneg (one_div_nonneg.mpr h₂.le) p)
  rw [show 2.69 / (1-(0.51*t)^2) = 2.69 * (1/(1-(0.51*t)^2)) by ring]
  linarith only [h,cmp]

def both {D : Type} [NormedAddCommGroup D] (μ : Measure S) (m : S → ℂ) (a b : ℕ → S → D)
    (i : ℕ) := moment μ m (a i) + moment μ m (b i)

def joint (μ : Measure S) (a b : ℕ → S → ℝ) (i : ℕ) := base μ (a i) + base μ (b i)

theorem positive {D : Type} [NormedAddCommGroup D] (a b : ℕ → S → D) (i : ℕ) :
    0 ≤ both μ m a b i := add_nonneg
  (integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  (integral_nonneg (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem drop {c : LocalColumn g} (p q : ClassComponent c) (small : c.area ≤ 25.2)
    (ht : 0 < t) (hu : t ≤ 0.065) (w : Weight μ m t) (ua : ∀ᵐ x ∂μ, 1 ≤ u x)
    (a b : ℕ → S → ℝ) (r s : ℕ → S → ℂ)
    (rows : ∀ i ∈ range 8, Row μ g eig m u (a i) (r i) ∧ Row μ g eig m u (b i) (s i))
    (mass : (∑ i ∈ range 8, both μ m a b i) ≤ 58*t^2)
    (grad : (∑ i ∈ range 8, both μ m r s i) ≤ 185*t^2)
    (size : (∑ i ∈ range 8, joint μ a b i) = c.Y.u^2)
    (e : ℕ → ℝ) (stressEq : ∀ i ∈ range 8, e i = stress μ m (r i) + stress μ m (s i))
    (tr : (∑ i ∈ range 8, e i) = 0)
    (split : ∃ x y : ℝ, x^2+y^2=t^2 ∧ ∑ i ∈ range 8, e i^2 = (p.scale*x)^2+(q.scale*y)^2) :
    loss t < g - eig := by
  by_contra! reject
  have cap : loss t ≤ 1 := by unfold loss; linarith only [hu,sq_nonneg t]
  have pos : 0 ≤ g - loss t := by linarith only [cap,c.spectrum.1]
  have top : g - loss t ≤ 2.69 := by linarith only [linear_loss ht.le hu,ht,c.projection.interval.2]
  have total : ∑ i ∈ range 8, joint μ a b i ≤ 1450 := by
    linarith only [size,small,c.pythagoras,c.density.2,sq_nonneg c.E.u]
  obtain ⟨x,y,h,n⟩ := split
  have big := stress_large p.classTest q.classTest x y e h n
  refine deficit ht hu e (both μ m a b) (both μ m r s) (joint μ a b) tr big
    (fun i _ => positive _ _ i) (fun i _ => positive _ _ i)
    (fun i _ => add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
    mass grad total ?_
  intro i hi
  obtain ⟨d₁,d₂⟩ := rows i hi
  rw [stressEq i hi,both,both,joint]
  linarith only [remainder d₁ w ua ht hu pos top reject,remainder d₂ w ua ht hu pos top reject]

#print axioms drop
end
end Klein.Stability.ComplexTest
