import RealQuintic

/-! Genus-two moduli in branch coordinates. We send one branch value
to infinity to write each curve as a monic quintic. Equivalence acts
on the entire projective branch locus, so it need not preserve this
choice of a distinguished branch point. -/
namespace Bolza.Geo
open Set
noncomputable section
set_option maxHeartbeats 1200000

/-- Matrix representatives of projective transformations. -/
structure Mobius where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  det : a*d - b*c ≠ 0

namespace Mobius

/-- Homogeneous coordinates [x:y] on the projective line.
The point at infinity is represented by none. -/
def project (x y : ℂ) : Option ℂ := if y = 0 then none else some (x/y)

def act (m : Mobius) : Option ℂ → Option ℂ
  | none => project m.a m.c
  | some z => project (m.a*z+m.b) (m.c*z+m.d)

theorem project_scale (x y s : ℂ) (hs : s ≠ 0) :
    project (x*s) (y*s) = project x y := by
  by_cases h : y = 0
  · simp [project,h]
  simp [project,h,mul_ne_zero h hs,mul_div_mul_right _ _ hs]

theorem act_project (m : Mobius) (x y : ℂ) (h : x ≠ 0 ∨ y ≠ 0) :
    m.act (project x y) = project (m.a*x + m.b*y) (m.c*x + m.d*y) := by
  by_cases hy : y = 0
  · subst y
    have hx := h.resolve_right (not_not.mpr rfl)
    rw [show project x 0 = none by simp [project],act,mul_zero,mul_zero,add_zero,add_zero,
      project_scale _ _ _ hx]
  rw [show project x y = some (x/y) by simp [project,hy],act,← project_scale _ _ y hy]
  simp only [add_mul,mul_assoc,div_mul_cancel₀ _ hy]

theorem nonzero (m : Mobius) (x y : ℂ) (h : x ≠ 0 ∨ y ≠ 0) :
    m.a*x + m.b*y ≠ 0 ∨ m.c*x + m.d*y ≠ 0 := by
  by_contra! e
  rcases h with hx | hy
  · apply mul_ne_zero m.det hx
    linear_combination m.d * e.1 - m.b * e.2
  · apply mul_ne_zero m.det hy
    linear_combination m.a * e.2 - m.c * e.1

def identity : Mobius := ⟨1,0,0,1,by norm_num⟩

def comp (m n : Mobius) : Mobius :=
  ⟨m.a*n.a + m.b*n.c, m.a*n.b + m.b*n.d,
   m.c*n.a + m.d*n.c, m.c*n.b + m.d*n.d, by
    convert mul_ne_zero m.det n.det using 1
    ring⟩

def inverse (m : Mobius) : Mobius :=
  ⟨m.d,-m.b,-m.c,m.a,by simpa only [neg_mul_neg,mul_comm m.d] using m.det⟩

theorem act_identity : identity.act = id := by
  funext z
  cases z <;> simp [identity,act,project]

theorem act_comp (m n : Mobius) : (m.comp n).act = m.act ∘ n.act := by
  funext z
  obtain ⟨x,y,h,rfl⟩ : ∃ x y : ℂ, (x ≠ 0 ∨ y ≠ 0) ∧ project x y = z := by
    cases z with
    | none => exact ⟨1,0,Or.inl one_ne_zero,by simp [project]⟩
    | some z => exact ⟨z,1,Or.inr one_ne_zero,by simp [project]⟩
  rw [Function.comp_apply,n.act_project x y h,m.act_project _ _ (n.nonzero x y h),
    act_project _ x y h]
  unfold comp
  congr 1 <;> ring

theorem act_inverse (m : Mobius) : m.inverse.act ∘ m.act = id := by
  rw [← act_comp]
  funext z
  cases z with
  | none => simp [act,comp,inverse,project,mul_comm m.c m.a]
  | some z =>
    have e : (m.inverse.comp m).act (some z) =
        project (z * (m.a*m.d-m.b*m.c)) (1 * (m.a*m.d-m.b*m.c)) := by
      rw [act]
      unfold comp inverse
      congr 1 <;> ring
    rw [e,project_scale _ _ _ m.det]
    simp [project]

theorem act_bijective (m : Mobius) : Function.Bijective m.act := by
  have h : m.inverse.inverse = m := by cases m; simp [inverse]
  have hi : Function.LeftInverse m.inverse.act m.act := congrFun (act_inverse m)
  have hj : Function.RightInverse m.inverse.act m.act :=
    congrFun (show m.act ∘ m.inverse.act = id by simpa only [h] using m.inverse.act_inverse)
  exact ⟨hi.injective,hj.surjective⟩

/-- A change of scalar representative fixes the transformation of the sphere. -/
theorem act_scale (m n : Mobius) (s : ℂ) (hs : s ≠ 0)
    (ha : n.a = m.a*s) (hb : n.b = m.b*s) (hc : n.c = m.c*s) (hd : n.d = m.d*s) :
    n.act = m.act := by
  funext z
  cases z with
  | none => rw [act,act,ha,hc,project_scale _ _ _ hs]
  | some z =>
    rw [act,act,ha,hb,hc,hd,mul_right_comm m.a s z,mul_right_comm m.c s z,
      ← add_mul,← add_mul,project_scale _ _ _ hs]

end Mobius

namespace Quintic

def branch (q : Quintic) : Set (Option ℂ) := {none} ∪ some '' {x | q.f x = 0}

theorem finite_branch (q : Quintic) (z : ℂ) : some z ∈ q.branch ↔ q.f z = 0 := by
  simp [branch]

theorem infinity_branch (q : Quintic) : none ∈ q.branch := by simp [branch]

def equivalent : Setoid Quintic where
  r p q := ∃ m : Mobius, m.act '' p.branch = q.branch
  iseqv := by
    constructor
    · intro p
      exact ⟨Mobius.identity,by rw [Mobius.act_identity,image_id]⟩
    · rintro p q ⟨m,e⟩
      exact ⟨m.inverse,by rw [← e,image_image,← Function.comp_def,m.act_inverse,image_id]⟩
    · rintro p q r ⟨m,e⟩ ⟨n,h⟩
      exact ⟨n.comp m,by rw [Mobius.act_comp,image_comp,e,h]⟩

end Quintic

abbrev Moduli : Type := Quotient Quintic.equivalent

namespace Quintic

def moduli (q : Quintic) : Moduli := Quotient.mk equivalent q

theorem moduli_eq (p q : Quintic) : p.moduli = q.moduli ↔
    ∃ m : Mobius, m.act '' p.branch = q.branch :=
  ⟨Quotient.exact,@Quotient.sound _ equivalent p q⟩

theorem onto : Function.Surjective moduli := by
  intro s
  exact Quotient.exists_rep s

#print axioms Mobius.act_bijective
#print axioms moduli_eq
#print axioms onto
end Quintic
end
end Bolza.Geo
