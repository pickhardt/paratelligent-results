import LCPath

/-! # Distinct intersection pairs cannot be close in both parameters -/
namespace Klein.Primitive
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 24000

namespace Lifted
variable {l : ℕ → ℝ}

theorem dot_bound {u v : V} (h : unit u) (k : unit v) : |dot u v| ≤ 1 := by
  unfold unit dot at *
  rw [abs_le]
  constructor
  · linarith only [h,k,sq_nonneg (u.1+v.1),sq_nonneg (u.2+v.2)]
  · linarith only [h,k,sq_nonneg (u.1-v.1),sq_nonneg (u.2-v.2)]

theorem triangle {u v : V} (h : unit u) (k : unit v) (r s : ℝ) :
    lor (ray r u) (ray s v) ≤ cosh (|r|+|s|) := by
  have e := mul_le_of_le_one_right (abs_nonneg (sinh r * sinh s)) (dot_bound h k)
  rw [← abs_mul,abs_mul (sinh r),abs_sinh,abs_sinh] at e
  have g := (neg_le_abs _).trans e
  rw [cosh_add,cosh_abs,cosh_abs]
  simp only [lor,dot,ray] at *
  linear_combination g

theorem equality {u v : V} (h : det u v ≠ 0) {r s : ℝ} (e : ray r u = ray s v) :
    r = 0 ∧ s = 0 := by
  have h₁ : sinh r*u.1 = sinh s*v.1 := congrArg (fun x => x.2.1) e
  have h₂ : sinh r*u.2 = sinh s*v.2 := congrArg (fun x => x.2.2) e
  unfold det at h
  constructor
  · apply sinh_eq_zero.mp
    apply mul_right_cancel₀ h
    linear_combination v.2*h₁ - v.1*h₂
  · apply sinh_eq_zero.mp
    apply mul_right_cancel₀ h
    linear_combination u.2*h₁ - u.1*h₂

namespace Family
variable (a : Family l)
include a in
theorem shortest : ∃ ε : ℝ, 0 < ε ∧ ∀ i, ε ≤ l i := by
  let t := (a.proper (l 0+1)).toFinset
  have m (i) : i ∈ t ↔ l i < l 0+1 := Set.Finite.mem_toFinset _
  have h : 0 ∈ t := (m 0).mpr (by linarith)
  obtain ⟨i,hi,u⟩ := Finset.exists_min_image t l ⟨0,h⟩
  refine ⟨l i,a.positiveLength i,fun j => ?_⟩
  by_cases k : j ∈ t
  · exact u j k
  · rw [m] at k
    exact (u 0 h).trans (by linarith)

theorem unique {i j : ℕ} {p q : V} (hp : p ∈ a.hits i j) (hq : q ∈ a.hits i j)
    (small : ∀ d, |q.1-p.1| + |q.2-p.2| < l d) : p = q := by
  let u := a.tangent i p.1
  let v := a.tangent j p.2
  let r := q.1-p.1
  let s := q.2-p.2
  have h : ray r u = ray s v := by
    by_contra ne
    have e : a.proj (a.path i p.1) (ray r u) = a.proj (a.path i p.1) (ray s v) := by
      rw [a.exponential i p.1, hp.2.2.2,a.exponential j p.2]
      unfold r s
      rw [add_sub_cancel,add_sub_cancel,hq.2.2.2]
    have I := a.speed i p.1
    have J := a.speed j p.2
    obtain ⟨d,n,hn,w⟩ := a.toCover.motion (valid I r) (valid J s) e ne
    have lbound : l d ≤ (n:ℝ)*l d :=
      le_mul_of_one_le_left (a.positiveLength d).le (by exact_mod_cast hn)
    have b := ((w.trans (triangle I J r s)))
    rw [cosh_le_cosh,abs_of_nonneg ((a.positiveLength d).le.trans lbound),
      abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))] at b
    exact (not_lt.mpr (lbound.trans b)) (small d)
  have z := equality (a.transverse _ _ hp.1 _ _ hp.2.2.2) h
  exact Prod.ext (sub_eq_zero.mp z.1).symm (sub_eq_zero.mp z.2).symm
#print axioms unique
end Family

end Lifted
end
end Klein.Primitive
