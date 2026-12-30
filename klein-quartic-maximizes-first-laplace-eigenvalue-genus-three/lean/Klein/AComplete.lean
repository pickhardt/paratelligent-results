import APlane

/-! A projective chord has no missing interior points. -/
namespace Klein.Primitive.Lifted.Darts
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 35000
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}

namespace Project

theorem coords {p : Space} (hp : upper p) (z : V) :
    xy p = z ↔ p.2 = p.1 • z := by
  have n := hp.2.ne'
  simp only [xy,Prod.ext_iff,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,div_eq_iff n,
    mul_comm _ p.1]

theorem back_xy {z : V} (h : upper (Cycles.liftPoint z)) : xy (Cycles.liftPoint z) = z :=
  (coords h _).mpr rfl

theorem linear {p u q : Space} (hp : upper p) (hq : upper q) {b : ℝ}
    (e : xy q = xy p + b • vel p u) : ∃ c s, q = span p u c s := by
  have n := hp.2.ne'
  have g := (coords hq _).mp e
  refine ⟨q.1*(1/p.1-b*u.1),q.1*b*p.1,?_⟩
  apply Prod.ext
  · simp [span];field_simp;ring
  change q.2 = _
  rw [g]
  ext <;> simp [xy,span,vel] <;> field_simp <;> ring

theorem complete {p u q : Space} (hp : upper p) (hq : upper q) {b : ℝ}
    (normal : lor p u = 0) (unitV : lor u u = -1)
    (e : xy q = xy p + b • vel p u) : ∃ t, q = flow p u t := by
  obtain ⟨c,s,rfl⟩ := linear hp hq e
  have h : lor p (span p u c s) = c := by
    have v := hp.1
    simp [lor,span,dot] at normal v ⊢
    linear_combination c*v + s*normal
  have pos : 0 < c := h ▸ future hp hq
  have eq : c^2 - s^2 = 1 := by
    have z := hq.1
    have v := hp.1
    simp [lor,span,dot] at normal unitV z v ⊢
    linear_combination z - c^2*v - 2*c*s*normal - s^2*unitV
  have p1 : 0 < c + s := by nlinarith only [pos,eq,sq_nonneg (c+s)]
  have g : (c+s)⁻¹ = c-s := by apply inv_eq_of_mul_eq_one_right; nlinarith only [eq]
  have a : sinh (log (c+s)) = s := by rw [sinh_eq,exp_neg,exp_log p1,g];ring
  have k : cosh (log (c+s)) = c := by rw [cosh_eq,exp_neg,exp_log p1,g];ring
  exact ⟨log (c+s),by rw [flow,a,k]⟩

#print axioms complete
end Project
end
end Klein.Primitive.Lifted.Darts
