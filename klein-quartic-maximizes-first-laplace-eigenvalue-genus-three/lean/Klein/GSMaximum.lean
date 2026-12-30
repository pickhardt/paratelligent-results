import GSOdd
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp

/-! # A finite choice of planes suffices

Only the planes belonging to the eight compression eigenvectors are
needed. Maximize the first odd quadratic form on each trace-zero unit
circle and take the largest of these eight maxima. This avoids any
assumption of a continuously chosen diagonalization. -/
namespace Klein.Moments
open Set Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

private abbrev P3 := ℝ × ℝ × ℝ
private def circle : Set P3 :=
  {p | p.1 + p.2.1 + p.2.2 = 0 ∧ p.1^2 + p.2.1^2 + p.2.2^2 = 1}

private theorem compact : IsCompact circle := by
  apply (isCompact_Icc (a:=((-1:ℝ),-1,-1)) (b:=((1:ℝ),1,1))).of_isClosed_subset
  · apply IsClosed.inter <;> apply isClosed_eq <;> fun_prop
  · rintro ⟨x,y,z⟩ ⟨_,h⟩
    change x^2+y^2+z^2 = 1 at h
    change ((-1:ℝ) ≤ x ∧ (-1:ℝ) ≤ y ∧ (-1:ℝ) ≤ z) ∧ (x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1)
    refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩ <;>
      nlinarith only [h,sq_nonneg x,sq_nonneg y,sq_nonneg z,sq_nonneg (x-1),
        sq_nonneg (x+1),sq_nonneg (y-1),sq_nonneg (y+1),sq_nonneg (z-1),sq_nonneg (z+1)]

variable {lam H : ℕ → ℝ} {p : Fin 8 → ℕ → ℝ}

private theorem scale_bound {h m : ℝ} (A : OddMoment h)
    (upper : ∀ v ∈ circle, A.energy v.1 v.2.1 v.2.2 ≤ m)
    (x y z : ℝ) (tr : x+y+z = 0) :
    A.energy x y z ≤ m*(x^2+y^2+z^2) := by
  have nn : 0 ≤ x^2+y^2+z^2 := by positivity
  rcases nn.eq_or_lt with e | pos
  · have a : x = 0 := by nlinarith [sq_nonneg y,sq_nonneg z]
    have b : y = 0 := by nlinarith [sq_nonneg x,sq_nonneg z]
    have c : z = 0 := by linarith
    simp [a,b,c,OddMoment.energy,OddMoment.form]
  let d := Real.sqrt (x^2+y^2+z^2)
  have dn : d ≠ 0 := (Real.sqrt_pos.2 pos).ne'
  have ds : d^2 = x^2+y^2+z^2 := Real.sq_sqrt nn
  have mem : (x/d,y/d,z/d) ∈ circle := by
    refine ⟨?_,?_⟩
    · change x/d+y/d+z/d = 0
      rw [← add_div,← add_div,tr,zero_div]
    · change (x/d)^2+(y/d)^2+(z/d)^2 = 1
      rw [div_pow,div_pow,div_pow,← add_div,← add_div,ds,div_self pos.ne']
  have k : A.energy (x/d) (y/d) (z/d) ≤ m := upper _ mem
  have j : A.energy x y z / d^2 = A.energy (x/d) (y/d) (z/d) := by
    unfold OddMoment.energy OddMoment.form
    field_simp
    ring
  rw [← j,ds] at k
  exact (div_le_iff₀ pos).mp k

theorem best (s : ∀ j : Fin 8, Slice lam H (p j)) :
    ∃ m : ℝ, (∃ v : Direction (H 1) (H 3) m, v.D = m) ∧
      ∀ j u v w, u+v+w=0 → (s j).first.energy u v w ≤ m*(u^2+v^2+w^2) := by
  let f : Fin 8 → P3 → ℝ := fun j v => (s j).first.energy v.1 v.2.1 v.2.2
  have ne : circle.Nonempty := ⟨((s 0).x,(s 0).y,(s 0).z),(s 0).trace,(s 0).unit⟩
  have cf (j : Fin 8) : Continuous (f j) := by unfold f OddMoment.energy OddMoment.form; fun_prop
  choose u hu maxu using fun j => compact.exists_isMaxOn ne (cf j).continuousOn
  obtain ⟨i,_,maxi⟩ := exists_max_image univ (fun j => f j (u j)) univ_nonempty
  let m := f i (u i)
  have bound (j : Fin 8) := scale_bound (s j).first (m:=m)
    (fun v hv => (maxu j hv).trans (maxi j (mem_univ _)))
  refine ⟨m,?_,bound⟩
  exact ⟨⟨(u i).1,(u i).2.1,(u i).2.2,(hu i).1,(hu i).2,(s i).first,(s i).third,m,
    (s i).third.form (u i).1 (u i).2.1 (u i).2.2,rfl,rfl,bound i,(s i).spectral⟩,rfl⟩

#print axioms best
end
end Klein.Moments
