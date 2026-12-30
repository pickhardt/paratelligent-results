import NGNames
/-! Nonzero scalar multiples have the same representative in the
column list. Multiplication followed by normalization is associative. -/
namespace Klein.Stability.Symmetry.Projective
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 22000

open ComplexColumn
open Klein.Column (group)
open Tiles

namespace Mat

def pivot (u : Mat) := if u.a = 0 then u.b else u.a
def fixed (u : Mat) := scaled (finv u.pivot) u

theorem pivot_nz {u : Mat} (h : u.good) : u.pivot ≠ 0 := by
  unfold pivot
  split
  · rename_i a; intro b; apply h; simp [det,a,b]
  · assumption

theorem normalized {u : Mat} (h : u.good) : u.fixed.canonical := by
  have e := inverse _ (pivot_nz h)
  by_cases b : u.a = 0
  · right; simpa [fixed,scaled,pivot,b] using e
  · left; simpa [fixed,scaled,pivot,b] using e

theorem adj_good {u : Mat} (h : u.good) : u.adj.good := by rwa [good,det_adj]
theorem mul_good {u v : Mat} (h : u.good) (k : v.good) : (u.mul v).good := by
  rw [good,det_mul]
  exact nz_mul _ _ h k
theorem scaled_good {u : Mat} {t : F} (h : u.good) (r : t ≠ 0) : (scaled t u).good := by
  rw [good,det_scaled,pow_two]
  exact nz_mul _ _ (nz_mul t t r r) h

theorem fixed_good {u : Mat} (h : u.good) : u.fixed.good :=
  scaled_good h (nz_inv (pivot_nz h))

theorem fixed_unique {u v : Mat} {t : F} (h : u.good) (k : v.canonical) (r : t ≠ 0)
    (e : u = scaled t v) : u.fixed = v := by
  refine scaled_eq (normalized h) k (s:=1) (t:=finv u.pivot * t)
    (by decide) (nz_mul _ _ (nz_inv (pivot_nz h)) r) ?_
  rw [scaled_one,fixed,← scaled_scaled,← e]

theorem normalize_scale {u : Mat} {t : F} (h : u.good) (r : t ≠ 0) :
    (scaled t u).fixed = u.fixed := by
  refine fixed_unique (scaled_good h r) (normalized h) (t:=t*u.pivot)
    (nz_mul _ _ r (pivot_nz h)) ?_
  rw [fixed,scaled_scaled,mul_assoc,mul_comm u.pivot,inverse _ (pivot_nz h),mul_one]

theorem scaled_mul (u v : Mat) (t : F) : (scaled t u).mul v = scaled t (u.mul v) := by
  ext <;> simp only [mul,scaled] <;> ring

theorem assoc (u v w : Mat) : (u.mul v).mul w = u.mul (v.mul w) := by
  ext <;> simp only [mul] <;> ring

theorem compose {u v w : Mat} (a : u.good) (b : v.good) (c : w.good) :
    ((u.mul v).fixed.mul w).fixed = (u.mul (v.mul w).fixed).fixed := by
  rw [fixed.eq_def (u.mul v),scaled_mul,normalize_scale (mul_good (mul_good a b) c)
    (nz_inv (pivot_nz (mul_good a b))),assoc,fixed.eq_def (v.mul w),mul_scaled,
    normalize_scale (mul_good a (mul_good b c)) (nz_inv (pivot_nz (mul_good b c)))]
#print axioms compose
end Mat

end
end Klein.Stability.Symmetry.Projective

