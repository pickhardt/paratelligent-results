import MWGreen
namespace Klein.Spline.Deck.Patches
open MeasureTheory Real Torus Axis Set Finset
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 32000

namespace Window

open Primitive.Lifted
variable {l : ℕ → ℝ} {ell a b c : ℝ} {C : Family l}

variable {lam : ℝ} {W : Primitive.Weak lam C.Point} {A : Area W}

def ip (A : Area W) (f g : C.Point → ℝ) := ∫ x, f x*g x ∂A.μ

namespace Pairing
variable (D : Pairing A)
variable {f r g s h t : C.Point → ℝ}

theorem split_right (d : W.domain f) (p : D.responseLaw g s) (q : D.responseLaw h t) :
    ip A f (fun x => s x+t x) = ip A f s + ip A f t := by
  letI := A.measurable
  simp only [ip,mul_add]
  exact integral_add (p.2 f d).1 (q.2 f d).1

theorem split_left (d : W.domain f) (e : W.domain g) (p : D.responseLaw h t) :
    ip A (fun x => f x+g x) t = ip A f t + ip A g t := by
  letI := A.measurable
  simp only [ip,add_mul]
  exact integral_add (p.2 f d).1 (p.2 g e).1

theorem expand (p : D.responseLaw f r) (q : D.responseLaw g s) (v : D.responseLaw h t) :
    ip A (fun x => f x+g x+h x) (fun x => r x+s x+t x) =
    ip A f r + ip A f s + ip A f t + (ip A g r + ip A g s + ip A g t) +
    (ip A h r + ip A h s + ip A h t) := by
  have m := D.add p q
  have n := D.add m v
  rw [D.split_left m.1 v.1 n,D.split_left p.1 q.1 n,
    D.split_right p.1 m v,D.split_right p.1 p q,
    D.split_right q.1 m v,D.split_right q.1 p q,
    D.split_right v.1 m v,D.split_right v.1 p q]

theorem upper (gap : G ≤ lam) (p : D.responseLaw f r) (fi : Integrable f A.μ)
    (L : ℝ) (mean : (∫ x, f x ∂A.μ) = mass*L) :
    ip A f r ≤ mass^2/(8*π)*L^2 := by
  letI := A.measurable
  have sq : Integrable (fun x => (f x)^2) A.μ := by simpa only [sq] using D.test f f p.1 p.1
  have v := A.rayleigh f p.1 fi sq
  have u : 0 < G := by norm_num [G]
  have le := div_le_div_of_nonneg_left (A.positive _ p.1) u gap
  rw [mean,mul_pow,mul_comm lam,← le_div_iff₀ (u.trans_le gap)] at v
  have z := (p.2 f p.1).2
  rw [D.square f p.1] at z
  rw [ip,z,div_mul_eq_mul_div]
  simp only [pow_two] at v ⊢
  linarith only [v,le]
end Pairing

def Hit.reverse {i j k : ℕ} (w : Hit C i j k) : Hit C j i k where
  s := w.t
  t := w.s
  same := w.same.symm
  word := by
    obtain ⟨e,d,h⟩ := w.word
    refine ⟨e,d,?_⟩
    rw [← h]
    congr 1
    rcases d with rfl | rfl <;> simp [spin,tr,Axis.mul,Axis.boost] <;> ring

#print axioms Pairing.upper
#print axioms Hit.reverse

end Window
end
end Klein.Spline.Deck.Patches
