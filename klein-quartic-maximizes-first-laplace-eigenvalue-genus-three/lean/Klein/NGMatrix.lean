import JMIndex
import LBNames
import Mathlib.Data.ZMod.Basic
/-! Projective matrix algebra in characteristic seven.
Representatives are compared up to a nonzero scalar, including
when we transpose the roles of a group element and its inverse. -/
namespace Klein.Stability.Symmetry.Projective
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 22000


abbrev F := ZMod 7

theorem nz_mul : ∀ a b : F, a ≠ 0 → b ≠ 0 → a*b ≠ 0 := by decide +kernel
def finv (a : F) : F := (Klein.Column.inv a.val : ℕ)
theorem inverse : ∀ a : F, a ≠ 0 → finv a * a = 1 := by decide +kernel

theorem nz_inv {a : F} (h : a ≠ 0) : finv a ≠ 0 := by
  intro e
  have k := inverse a h
  rw [e,zero_mul] at k
  exact (by decide : (0:F) ≠ 1) k

theorem undo {a b c : F} (h : a ≠ 0) (p : a*b = a*c) : b = c := by
  have t := congrArg (fun x : F => finv a * x) p
  simpa only [← mul_assoc,inverse a h,one_mul] using t

@[ext] structure Mat where
  a : F
  b : F
  c : F
  d : F

namespace Mat
def id : Mat := ⟨1,0,0,1⟩
def adj (u : Mat) : Mat := ⟨u.d,-u.b,-u.c,u.a⟩
def mul (u v : Mat) : Mat := ⟨u.a*v.a+u.b*v.c, u.a*v.b+u.b*v.d,
    u.c*v.a+u.d*v.c, u.c*v.b+u.d*v.d⟩
def scaled (t : F) (u : Mat) : Mat := ⟨t*u.a,t*u.b,t*u.c,t*u.d⟩
def det (u : Mat) : F := u.a*u.d - u.b*u.c
def tr (u : Mat) : F := u.a+u.d
def good (u : Mat) := u.det ≠ 0
def marked (u : Mat) := u.tr^2 = 6*u.det
def canonical (u : Mat) := u.a = 1 ∨ (u.a = 0 ∧ u.b = 1)

theorem det_adj (u : Mat) : u.adj.det = u.det := by simp only [det,adj];ring
theorem det_mul (u v : Mat) : (u.mul v).det = u.det*v.det := by simp only [det,mul];ring
theorem det_scaled (t : F) (u : Mat) : (scaled t u).det = t^2*u.det := by
  simp only [det,scaled];ring

theorem tr_scaled (t : F) (u : Mat) : (scaled t u).tr = t*u.tr := by
  simp only [tr,scaled];ring
theorem adj_mul (u : Mat) : u.adj.mul u = scaled u.det id := by
  ext <;> simp only [mul,adj,scaled,id,det] <;> ring
theorem mul_id (u : Mat) : u.mul id = u := by ext <;> simp [mul,id]
theorem id_mul (u : Mat) : id.mul u = u := by ext <;> simp [mul,id]
theorem adj_id : id.adj = id := by ext <;> simp [adj,id]
theorem cancel (u v : Mat) : u.mul (u.adj.mul v) = scaled u.det v := by
  ext <;> simp only [mul,adj,det,scaled] <;> ring
theorem mul_scaled (u v : Mat) (t : F) : u.mul (scaled t v) = scaled t (u.mul v) := by
  ext <;> simp only [mul,scaled] <;> ring
theorem scaled_scaled (t r : F) (u : Mat) : scaled t (scaled r u) = scaled (t*r) u := by
  ext <;> simp only [scaled,mul_assoc]
theorem scaled_one (u : Mat) : scaled 1 u = u := by ext <;> simp [scaled]
theorem scaled_eq {u v : Mat} {s t : F} (h : canonical u) (j : canonical v)
    (hs : s ≠ 0) (ht : t ≠ 0) (e : scaled s u = scaled t v) : u = v := by
  have a := congrArg Mat.a e
  have b := congrArg Mat.b e
  simp only [scaled] at a b
  have k : s = t := by
    rcases h with p | ⟨p,r⟩ <;> rcases j with q | ⟨q,l⟩
    · simpa [p,q] using a
    · exact (hs (by simpa [p,q] using a)).elim
    · exact (ht (by simpa [p,q] using a.symm)).elim
    · simpa [r,l] using b
  subst t
  exact Mat.ext (undo hs a) (undo hs b) (undo hs (congrArg Mat.c e)) (undo hs (congrArg Mat.d e))
#print axioms scaled_eq
end Mat

end
end Klein.Stability.Symmetry.Projective

