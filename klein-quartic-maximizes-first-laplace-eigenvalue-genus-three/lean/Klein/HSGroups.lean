import HSDisk

/-! # Crossing in the published order of summation

Both outer sums are ordinary limits of finite partial sums. In the
spectral channel the finite degeneracy sum is performed first, as in
(3.111). The equivalence `index` only specifies how these repeated
eigenvalues are listed. In particular absolute convergence after
flattening the multiplicities is a conclusion.
-/
namespace Klein.KMP
open Moments Normal Filter Finset
open scoped Topology InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1900000

def Series (f : ℕ → ℂ) (z : ℂ) : Prop :=
  Tendsto (fun n => ∑ i ∈ range n, f i) atTop (𝓝 z)

structure Groups where
  mult : ℕ → ℕ
  index : ((k : ℕ) × Fin (mult k)) ≃ ℕ

def Groups.group (g : Groups) (f : ℕ → ℂ) (k : ℕ) :=
  ∑ j : Fin (g.mult k), f (g.index ⟨k,j⟩)

theorem Groups.regroup (g : Groups) {f : ℕ → ℂ} {v : ℂ} (h : HasSum f v) :
    Series (g.group f) v := by
  apply HasSum.tendsto_sum_nat
  apply (g.index.hasSum_iff.mpr h).sigma
  intro k
  exact hasSum_fintype _

theorem positive_series {f : ℕ → ℝ} {z : ℂ}
    (p : ∀ n, 0 ≤ f n) (h : Series (fun n => ↑(f n)) z) : Summable f := by
  have e := (Complex.continuous_re.tendsto z).comp h
  apply HasSum.summable (a := z.re)
  apply (hasSum_iff_tendsto_nat_of_nonneg p _).mpr
  simpa only [Function.comp_def,Complex.re_sum,Complex.ofReal_re] using e

theorem Groups.positive (g : Groups) {f : ℕ → ℝ} {z : ℂ}
    (p : ∀ n, 0 ≤ f n) (h : Series (g.group (fun n => ↑(f n))) z) : Summable f := by
  rw [← g.index.summable_iff]
  apply (summable_sigma_of_nonneg (f := f ∘ g.index) (fun _ => p _)).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable,?_⟩
  simp only [Function.comp_apply,tsum_fintype]
  apply positive_series (fun _ => sum_nonneg (fun _ _ => p _)) (z := z)
  simpa only [Groups.group,Complex.ofReal_sum] using h

/-- Equation (3.111), divided by z² with its removable value at 0.
Only the closed disk of radius 1/4 and the point −1/2 are used. -/
structure Published (lam : ℕ → ℝ) (d : Fields) (b : Basis3) (g : Groups) where
  packet : ∀ i, Packet i
  identity : ∀ z : ℂ, ‖z‖ ≤ 1/4 ∨ z = -1/2 → ∀ j k l r : Fin 3, ∃ L : ℂ,
    Series (fun i => D i z * (packet i).product j k l r) L ∧
    Series (g.group (fun n => Normal.T (lam n) z * (d.c b n j r * d.c b n k l)))
      (L - 1/(1-z)^2 * (d.c₀ b j r*d.c₀ b k l))

theorem Fields.norm_product (d : Fields) (b : Basis3) (n : ℕ) (j k : Fin 3) :
    d.c b n j k * d.c b n k j = ↑(‖d.c b n j k‖^2) := by
  have h : d.c b n k j = conj (d.c b n j k) := by
    rw [d.entry,d.entry,inner_conj_symm,d.hermitian n]
  rw [h,Complex.mul_conj,Complex.normSq_eq_norm_sq]

def boundD (i : ℕ) := ∑' j, discrete (i+j) i * (1/4:ℝ)^(i+j)
def boundT (x : ℝ) := 4/9 * value x

theorem boundD_nonneg (i : ℕ) : 0 ≤ boundD i :=
  tsum_nonneg (fun j => mul_nonneg (nonnegD _ _) (by positivity))

theorem boundT_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ boundT x :=
  mul_nonneg (by norm_num) (tsum_nonneg (fun a => mul_nonneg (Ppos hx a) (by positivity)))

theorem T_bound (x : ℝ) : Normal.T x (-1/2) = ↑(boundT x) := by
  rw [T_negative,boundT];push_cast;rfl

theorem Packet.estimate {i : ℕ} (p : Packet i) (j k l r : Fin 3) :
    ‖p.product j k l r‖ ≤ p.size j k^2 + p.size r l^2 := by
  rw [Packet.size,Packet.size,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
    ← sum_add_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro a _
  rw [norm_mul,Complex.norm_conj]
  nlinarith [sq_nonneg (‖p.f j k a‖ - ‖p.f r l a‖)]

namespace Published
variable {lam : ℕ → ℝ} {d : Fields} {b : Basis3} {g : Groups} (a : Published lam d b g)

theorem direct (j k l r : Fin 3) :
    Summable (fun i => D i (1/4) * (a.packet i).product j k l r) := by
  have q (j k : Fin 3) : Summable (fun i => boundD i * (a.packet i).size j k ^ 2) := by
    obtain ⟨L,t,_⟩ := a.identity (1/4) (Or.inl (by norm_num)) j k k j
    apply positive_series (fun i => mul_nonneg (boundD_nonneg _) (sq_nonneg _)) (z := L)
    simpa only [boundD,D_positive,Packet.direct,Complex.ofReal_mul] using t
  apply Summable.of_norm_bounded _ ((q j k).add (q r l))
  intro i
  change _ ≤ boundD i * _ + boundD i * _
  rw [← mul_add,norm_mul,show D i (1/4) = ↑(boundD i) from D_positive i,Complex.norm_of_nonneg (boundD_nonneg i)]
  exact mul_le_mul_of_nonneg_left ((a.packet i).estimate j k l r) (boundD_nonneg i)

include a in
theorem negative (h : ∀ n, 0 ≤ lam n) (j k l r : Fin 3) :
    Summable (fun n => Normal.T (lam n) (-1/2) * (d.c b n j r * d.c b n k l)) := by
  have q (j k : Fin 3) : Summable (fun n => boundT (lam n) * ‖d.c b n j k‖^2) := by
    obtain ⟨L,_,t⟩ := a.identity (-1/2) (Or.inr rfl) j k j k
    apply g.positive (fun n => mul_nonneg (boundT_nonneg (h n)) (sq_nonneg _)) (z := L-1/(1-(-1/2:ℂ))^2 * (d.c₀ b j k*d.c₀ b k j))
    simpa only [T_bound,d.norm_product,Complex.ofReal_mul] using t
  apply Summable.of_norm_bounded _ ((q j r).add (q k l))
  intro n
  change _ ≤ boundT (lam n) * _ + boundT (lam n) * _
  rw [← mul_add,norm_mul,norm_mul,T_bound,Complex.norm_of_nonneg (boundT_nonneg (h n))]
  apply mul_le_mul_of_nonneg_left _ (boundT_nonneg (h n))
  nlinarith [sq_nonneg (‖d.c b n j r‖ - ‖d.c b n k l‖)]
end Published
end
end Klein.KMP
