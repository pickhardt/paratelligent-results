import HHGeometry

/-! # Displacement in normal coordinates on the hyperboloid

At each base point use an oriented orthonormal frame in the covering
plane. The primitive spectrum enters through conjugacy of each deck
motion to a positive power of a primitive boost. -/
namespace Klein.Primitive
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 24000

namespace Lifted
variable {l : ℕ → ℝ}

abbrev V := ℝ × ℝ
abbrev Space := ℝ × ℝ × ℝ
def dot (u v : V) := u.1*v.1 + u.2*v.2
def det (u v : V) := u.1*v.2 - u.2*v.1
def unit (u : V) := dot u u = 1
def lor (u v : Space) := u.1*v.1 - dot u.2 v.2
def upper (x : Space) := lor x x = 1 ∧ 0 < x.1
def base : Space := (1,0,0)
def ray (s : ℝ) (u : V) : Space := (cosh s,sinh s*u.1,sinh s*u.2)
def boost (d : ℝ) (u : Space) : Space :=
  (cosh d*u.1+sinh d*u.2.1,sinh d*u.1+cosh d*u.2.1,u.2.2)

theorem baseOk : upper base := by norm_num [upper,lor,dot,base]
theorem valid {u : V} (h : unit u) (t : ℝ) : upper (ray t u) := by
  refine ⟨?_,cosh_pos _⟩
  simp only [lor,dot,ray]
  unfold unit dot at h
  linear_combination cosh_sq_sub_sinh_sq t - sinh t ^ 2 * h

theorem far {u : V} {s : ℝ} (p : 0 < s) : base ≠ ray s u := by
  intro e
  have k : 1 = cosh s := congrArg Prod.fst e
  have v := cosh_sq_sub_sinh_sq s
  rw [← k] at v
  nlinarith only [v, sq_pos_of_pos (sinh_pos_iff.mpr p)]

theorem distinct {u v : V} {s t : ℝ} (a : 0 < s) (d : det u v ≠ 0) :
    ray s u ≠ ray t v := by
  intro h
  have h₁ : sinh s*u.1 = sinh t*v.1 := congrArg (fun x => x.2.1) h
  have h₂ : sinh s*u.2 = sinh t*v.2 := congrArg (fun x => x.2.2) h
  apply d
  apply mul_left_cancel₀ (sinh_pos_iff.mpr a).ne'
  unfold det
  linear_combination v.2*h₁ - v.1*h₂

theorem lower {x : Space} (h : upper x) (d : ℝ) : cosh d ≤ lor x (boost d x) := by
  have k := h.1
  simp only [lor,dot,boost] at *
  linear_combination -cosh d*k + mul_nonneg (sub_nonneg.mpr (one_le_cosh d)) (sq_nonneg x.2.2)

structure Cover (l : ℕ → ℝ) where
  Point : Type
  proj : Point → Space → Point
  Deck : Type
  act : Point → Deck → Space → Space
  diagonal : Point → Deck → Space → Space
  lorentz : ∀ x d p q, lor (diagonal x d p) (diagonal x d q) = lor p q
  positive : ∀ x d p, upper p → upper (diagonal x d p)
  orbit : ∀ x p q, upper p → upper q → proj x p = proj x q → ∃ d, act x d p = q
  normal : ∀ x d, (∃ p, act x d p ≠ p) → ∃ i n : ℕ, 1 ≤ n ∧
    ∀ p, diagonal x d (act x d p) = boost (n*l i) (diagonal x d p)

theorem Cover.motion (U : Cover l) {x : U.Point} {p q : Space}
    (hp : upper p) (hq : upper q) (e : U.proj x p = U.proj x q)
    (ne : p ≠ q) : Displaces l (lor p q) := by
  obtain ⟨d,rfl⟩ := U.orbit x p q hp hq e
  obtain ⟨i,n,nz,f⟩ := U.normal x d ⟨p,Ne.symm ne⟩
  refine ⟨i,n,nz,?_⟩
  rw [← U.lorentz x d, f]
  exact lower (U.positive x d p hp) _

#print axioms Cover.motion

end Lifted
end
end Klein.Primitive
