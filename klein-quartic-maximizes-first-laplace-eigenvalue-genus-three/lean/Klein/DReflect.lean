import DSector

/-! # Reflection across each side

For a unit spacelike normal the Lorentz reflection preserves the norm.
Its pairing with the original point is at least one, keeping its image
on the upper sheet. Each support is evaluation against such a normal.
-/

namespace Klein.Hexagonal
open Real UnitVector
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000

structure Spacelike where
  t : ℝ
  x : ℝ
  y : ℝ
  unit : x^2 + y^2 - t^2 = 1

namespace Spacelike

def eval (n : Spacelike) (p : UnitVector) := n.x * p.x + n.y * p.y - n.t * p.time

theorem mirror_norm (n : Spacelike) (p : UnitVector) :
    (p.time - 2 * n.eval p * n.t)^2 - (p.x - 2 * n.eval p * n.x)^2 -
      (p.y - 2 * n.eval p * n.y)^2 = 1 := by
  have h : n.eval p = n.x * p.x + n.y * p.y - n.t * p.time := rfl
  linear_combination p.norm - 4 * (n.eval p)^2 * n.unit - 4 * n.eval p * h

private theorem upper {t x y : ℝ} (p : UnitVector) (h : t^2 - x^2 - y^2 = 1)
    (hp : 0 < p.time * t - p.x * x - p.y * y) : 0 < t := by
  by_contra hu
  have hn : t < 0 := lt_of_le_of_ne (not_lt.mp hu) (by
    intro e
    rw [e] at h
    linarith only [sq_nonneg x,sq_nonneg y,h])
  let q : UnitVector := ⟨-t,-x,-y,neg_pos.mpr hn,by simpa using h⟩
  have k := large p q
  simp only [pair,q] at k
  linarith only [hp,k]

def mirror (n : Spacelike) (p : UnitVector) : UnitVector where
  time := p.time - 2 * n.eval p * n.t
  x := p.x - 2 * n.eval p * n.x
  y := p.y - 2 * n.eval p * n.y
  positive := by
    apply upper p (mirror_norm n p)
    calc
      0 < 1 + 2 * (n.eval p)^2 := by linarith only [sq_nonneg (n.eval p)]
      _ = _ := by unfold eval; linear_combination -p.norm
  norm := mirror_norm n p

theorem eval_mirror (n : Spacelike) (p : UnitVector) :
    n.eval (n.mirror p) = -n.eval p := by
  change n.x * (p.x - 2 * n.eval p * n.x) + n.y * (p.y - 2 * n.eval p * n.y) -
    n.t * (p.time - 2 * n.eval p * n.t) = -n.eval p
  have h : n.eval p = n.x * p.x + n.y * p.y - n.t * p.time := rfl
  linear_combination -2 * n.eval p * n.unit - h

theorem mirror_twice (n : Spacelike) (p : UnitVector) : n.mirror (n.mirror p) = p := by
  have h := eval_mirror n p
  simp only [mirror] at h
  apply vector_ext <;> simp only [mirror,h] <;> ring

theorem mirror_pair (n : Spacelike) (p q : UnitVector) :
    pair (n.mirror p) (n.mirror q) = pair p q := by
  have hp : n.eval p = n.x * p.x + n.y * p.y - n.t * p.time := rfl
  have hq : n.eval q = n.x * q.x + n.y * q.y - n.t * q.time := rfl
  simp only [pair,mirror]
  linear_combination -4 * n.eval p * n.eval q * n.unit - 2 * n.eval q * hp -
    2 * n.eval p * hq

def reflect (n : Spacelike) : UnitVector ≃ᵢ UnitVector where
  toFun := n.mirror
  invFun := n.mirror
  left_inv := mirror_twice n
  right_inv := mirror_twice n
  isometry_toFun := Isometry.of_dist_eq fun p q => by
    rw [plane_dist,plane_dist,mirror_pair]

end Spacelike

def normal (a b c : ℝ) : Fin 6 → Spacelike :=
  let d := crossing a b c
  let e := crossing a c b
  ![⟨0,1,0,by norm_num⟩,
    ⟨0,0,1,by norm_num⟩,
    ⟨-sinh d,-cosh d,0,by simp⟩,
    ⟨-sinh b * cosh d,-sinh b * sinh d,-cosh b,by
      linear_combination cosh_sq_sub_sinh_sq b - sinh b^2 * cosh_sq_sub_sinh_sq d⟩,
    ⟨-sinh e * cosh a,-cosh e,-sinh e * sinh a,by
      linear_combination cosh_sq_sub_sinh_sq e - sinh e^2 * cosh_sq_sub_sinh_sq a⟩,
    ⟨-sinh a,0,-cosh a,by simp⟩]

theorem normal_eval (a b c : ℝ) (i : Fin 6) (p : UnitVector) :
    (normal a b c i).eval p = support a b c i p := by
  fin_cases i <;> simp [normal,Spacelike.eval,support,west,entry,topLeft,above] <;> ring

def reflection (a b c : ℝ) (i : Fin 6) : UnitVector ≃ᵢ UnitVector :=
  (normal a b c i).reflect

theorem reflection_support (a b c : ℝ) (i : Fin 6) (p : UnitVector) :
    support a b c i (reflection a b c i p) = -support a b c i p := by
  rw [← normal_eval, ← normal_eval]
  exact Spacelike.eval_mirror _ _

theorem reflection_fix (a b c : ℝ) (i : Fin 6) (p : UnitVector)
    (h : support a b c i p = 0) : reflection a b c i p = p := by
  change (normal a b c i).mirror p = p
  rw [← normal_eval] at h
  apply vector_ext <;> simp [Spacelike.mirror,h]

theorem reflection_twice (a b c : ℝ) (i : Fin 6) (p : UnitVector) :
    reflection a b c i (reflection a b c i p) = p :=
  Spacelike.mirror_twice _ _

#print axioms reflection
#print axioms reflection_support
#print axioms reflection_fix
end
end Klein.Hexagonal
