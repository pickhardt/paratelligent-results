import MCRibbon

/-! # Central projection of a complete hyperbolic geodesic
The oriented chord is computed from a point and one unit tangent
on the hyperboloid. Every point of the chord inside the disk occurs. -/
namespace Klein.Primitive.Lifted.Darts
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 35000
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

namespace Project
def xy (p : Space) : V := (p.2.1/p.1,p.2.2/p.1)
def vel (p u : Space) : V := (p.1*u.2.1-u.1*p.2.1,p.1*u.2.2-u.1*p.2.2)
def det3 (p u v : Space) := p.1 * det u.2 v.2 - u.1 * det p.2 v.2 + v.1 * det p.2 u.2
def span (p u : Space) (c s : ℝ) := c • p + s • u
def flow (p u : Space) (t : ℝ) := span p u (cosh t) (sinh t)

theorem orient (p u v : Space) : det (vel p u) (vel p v) = p.1 * det3 p u v := by
  simp only [vel,det3,det]; ring

theorem xy_inside {p : Space} (h : upper p) : dot (xy p) (xy p) < 1 := by
  have n := h.2.ne'
  have k := h.1
  simp only [lor,dot] at k
  simp only [dot,xy]
  field_simp
  apply (div_lt_iff₀ (mul_pos h.2 h.2)).mpr
  nlinarith only [k]

theorem direction {p q u v : Space} {t : ℝ} (ne : t ≠ 0)
    (h : q = flow p u t) (e : p = flow q v (-t)) : vel p u = vel q v := by
  have g : sinh t • vel q v = sinh t • vel p u := by
    calc
      _ = -vel q p := by
        conv => rhs; rw [e]
        ext <;> simp [flow,span,vel] <;> ring
      _ = _ := by
        conv => lhs; rw [h]
        ext <;> simp [flow,span,vel] <;> ring
  exact (smul_right_injective V (sinh_ne_zero.mpr ne) g).symm

theorem chord {p q u : Space} {t : ℝ} (hp : upper p) (hq : upper q) (h : q = flow p u t) :
    ∃ b : ℝ, xy q = xy p + b • vel p u := by
  refine ⟨sinh t / (q.1*p.1),?_⟩
  have n := hp.2.ne'
  have m := hq.2.ne'
  ext <;> simp [xy,vel] <;> field_simp <;> rw [h] <;> simp [flow,span] <;> ring

theorem future {p q : Space} (hp : upper p) (hq : upper q) : 0 < lor p q := by
  have h := hp.1
  have k := hq.1
  have u : dot p.2 q.2 ^2 ≤ dot p.2 p.2 * dot q.2 q.2 := by
    unfold dot
    nlinarith only [sq_nonneg (p.2.1*q.2.2-p.2.2*q.2.1)]
  unfold lor at *
  rw [show dot p.2 p.2 = p.1*p.1 - 1 by linarith only [h],
    show dot q.2 q.2 = q.1*q.1 - 1 by linarith only [k]] at u
  have t : (1:ℝ) ≤ p.1*p.1 := by unfold dot at h; nlinarith only [h,sq_nonneg p.2.1,sq_nonneg p.2.2]
  have b : dot p.2 q.2 ^ 2 < (p.1*q.1)^2 := by nlinarith only [u,t,sq_pos_of_pos hq.2]
  exact sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) (lt_of_pow_lt_pow_left₀ 2 (mul_pos hp.2 hq.2).le
    (by rw [sq_abs];exact b)))

#print axioms chord
end Project
end
end Klein.Primitive.Lifted.Darts
