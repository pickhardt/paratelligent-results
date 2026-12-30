import UNonaxis
import UOrigin
import UHouse

/-! An order unit carrying the origin into the triangle is diagonal.
At the two compact places the same unit equation bounds the coefficients
needed to rule out the first nonzero shell. -/
namespace Klein.Stability.Tiles.Triangulation.Hurwitz
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 29000

private theorem shell_coordinate {f : ℝ → ℝ} (hf : IntegralCubic f)
    (b : ∀ x, cubic x = 0 → f x ^ 2 ≤ 1.69 ^ 2) :
    (∀ x, cubic x = 0 → f x = 0) ∨ (∀ x, cubic x = 0 → f x ^ 2 = 1) := by
  have k (x : ℝ) (hx : cubic x = 0) : |f x| ≤ 1.69 := by
    nlinarith only [sq_abs (f x),b x hx]
  rcases house_all hf k with h|h|h
  · exact .inl h
  · exact .inr fun x hx => by rw [h x hx]; norm_num
  · exact .inr fun x hx => by rw [h x hx]; norm_num

private theorem odd_coordinate {f g : ℝ → ℝ} (hf : IntegralCubic f)
    (hg : ∀ x, cubic x = 0 → g x ^ 2 = 1)
    (p : ∀ x, cubic x = 0 → (2*f x+g x)^2 ≤ 1+t x^2) :
    (2*f eta+g eta)^2 = 1 := by
  have b (x : ℝ) (hx : cubic x = 0) : (2*f x+g x)^2 ≤ 5 := by
    have u : x ≤ 2 := by
      rcases le_or_gt x 1 with h|h
      · linarith only [h]
      obtain ⟨_,_,be,_,_,_⟩ := bounds hx h
      linarith only [be.2]
    linarith only [p x hx,t_sq_at hx,u]
  have k (x : ℝ) (hx : cubic x = 0) : |f x| ≤ 1.69 := by
    have v : -2.3 ≤ 2*f x+g x ∧ 2*f x+g x ≤ 2.3 := by
      constructor <;> nlinarith only [b x hx]
    rw [abs_le]
    rcases sq_eq_one_iff.mp (hg x hx) with e|e <;> constructor <;> linarith only [v,e]
  have m := b eta eta_spec.1
  rcases house hf k with h|h|h <;> rcases sq_eq_one_iff.mp (hg eta eta_spec.1) with e|e <;>
    norm_num [h,e] at m ⊢

theorem origin_kind (q : Hurwitz) (hq : q.nrd eta = 1) (m : q.act 0 ∈ region) :
    q.c eta = 0 ∧ q.d eta = 0 ∧ (q.a eta = 0 ∨ q.b eta = 0) := by
  obtain ⟨s,b⟩ := q.small_cd hq m
  have c := shell_coordinate q.ic (fun x hx => by linarith only [b x hx,sq_nonneg (q.d x)])
  have d := shell_coordinate q.id (fun x hx => by linarith only [b x hx,sq_nonneg (q.c x)])
  have split_one (x : ℝ) (hx : cubic x = 0) (cd : q.c x^2 + q.d x^2 = 1) :
      q.trace x^2 + q.axis x^2 = 1 + t x^2 := by
    have a := q.split x
    rw [q.unit_at eta_spec.1 hx hq,cd] at a
    linarith only [a]
  rcases c with c|c <;> rcases d with d|d
  · refine ⟨c eta eta_spec.1,d eta eta_spec.1,?_⟩
    have ab (x : ℝ) (hx : cubic x = 0) : q.a x ^ 2 + q.b x ^ 2 = 1 := by
      simpa [nrd,c x hx,d x hx] using q.unit_at eta_spec.1 hx hq
    have k (x : ℝ) (hx : cubic x = 0) : |q.a x| ≤ 1.69 := by
      nlinarith only [ab x hx,sq_abs (q.a x),sq_nonneg (q.b x)]
    rcases house q.ia k with a|a|a
    · exact .inl a
    · right; nlinarith only [a,ab eta eta_spec.1]
    · right; nlinarith only [a,ab eta eta_spec.1]
  · have cd (x : ℝ) (hx : cubic x = 0) : q.c x^2 + q.d x^2 = 1 := by
      simp [c x hx,d x hx]
    exfalso
    refine q.exclude_one hq m (cd eta eta_spec.1) (.inr ⟨c eta eta_spec.1,?_⟩)
    have h := odd_coordinate q.ib d (fun x hx => by
      have k := split_one x hx (cd x hx)
      simp only [axis,c x hx,mul_zero,add_zero] at k
      linarith only [k,sq_nonneg (q.trace x)])
    simpa [axis,c eta eta_spec.1] using h
  · have cd (x : ℝ) (hx : cubic x = 0) : q.c x^2 + q.d x^2 = 1 := by
      simp [c x hx,d x hx]
    exfalso
    refine q.exclude_one hq m (cd eta eta_spec.1) (.inl ⟨d eta eta_spec.1,?_⟩)
    have h := odd_coordinate q.ia c (fun x hx => by
      have k := split_one x hx (cd x hx)
      simp only [trace,d x hx,mul_zero,sub_zero] at k
      linarith only [k,sq_nonneg (q.axis x)])
    simpa [trace,d eta eta_spec.1] using h
  · linarith only [s,c eta eta_spec.1,d eta eta_spec.1]

#print axioms origin_kind
end
end Klein.Stability.Tiles.Triangulation.Hurwitz
