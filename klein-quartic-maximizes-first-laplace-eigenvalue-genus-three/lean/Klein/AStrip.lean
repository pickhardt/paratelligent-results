import ADeck

/-! Fermi coordinates on the closed collar. The period is half open in
arclength, so the projection to the surface is genuinely injective. -/
namespace Klein.Core.Cylinder
open Real Matrix UpperHalfPlane Set
open scoped UpperHalfPlane MatrixGroups
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

def point (s r : ℝ) : ℍ :=
  ⟨⟨exp s * sinh r / cosh r, exp s / cosh r⟩, div_pos (exp_pos _) (cosh_pos _)⟩

theorem point_re (s r : ℝ) : (point s r).re = exp s * sinh r / cosh r := rfl
theorem point_im (s r : ℝ) : (point s r).im = exp s / cosh r := rfl

theorem in_tube {s r : ℝ} (h : |r| ≤ 1.48) : Tube (point s r) := by
  refine ⟨point s 0, by simp [point_re], ?_⟩
  have q : cosh (dist (point s r) (point s 0)) = cosh r := by
    rw [cosh_dist', point_re, point_re, point_im, point_im, sinh_zero, cosh_zero]
    field_simp [(exp_pos s).ne', (cosh_pos r).ne']
    have E := congrArg (fun u : ℝ => exp s ^ 2 * cosh r * u) (cosh_sq_sub_sinh_sq r)
    dsimp only at E
    linarith only [E]
  have e := cosh_le_cosh.mp q.le
  rw [abs_of_nonneg dist_nonneg] at e
  exact e.trans h

theorem point_injective {s t r q : ℝ} (h : point s r = point t q) : s = t ∧ r = q := by
  have ratio (a b : ℝ) : (point a b).re / (point a b).im = sinh b := by
    rw [point_re, point_im]
    field_simp [(exp_pos a).ne', (cosh_pos b).ne']
  have hr : r = q := sinh_injective (by rw [← ratio s, ← ratio t, h])
  subst q
  have im := congrArg UpperHalfPlane.im h
  rw [point_im, point_im] at im
  exact ⟨exp_injective ((div_left_inj' (cosh_pos r).ne').mp im), rfl⟩

theorem vertical_action (s : ℝ) (w : ℍ) :
    ((vertical s • w : ℍ) : ℂ) = (exp s : ℂ) * w := by
  change num (SpecialLinearGroup.toGLPos (vertical s)) w /
    denom (SpecialLinearGroup.toGLPos (vertical s)) w = _
  change ((exp (s/2) : ℂ) * w + (↑(0:ℝ) : ℂ)) /
    ((↑(0:ℝ) : ℂ)*w + (exp (-s/2) : ℂ)) = _
  simp only [Complex.ofReal_zero, zero_mul, zero_add, add_zero]
  apply (div_eq_iff (Complex.ofReal_ne_zero.mpr (exp_pos _).ne')).mpr
  rw [mul_right_comm, ← Complex.ofReal_mul, ← exp_add, show s + -s/2 = s/2 by ring]

theorem vertical_point (u s r : ℝ) : vertical u • point s r = point (u+s) r := by
  apply Subtype.ext
  change ((vertical u • point s r : ℍ) : ℂ) = (point (u+s) r : ℂ)
  rw [vertical_action]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
      coe_re, coe_im, point_re, point_im, exp_add] <;> ring

def rectangle (L : ℝ) := (Ico 0 L) ×ˢ (Icc (-1.48:ℝ) 1.48)

theorem injective {L : ℝ} {x : Box.Point} (ref : Box.Reference L x)
    {Γ : Subgroup SL(2,ℝ)} (sys : Systolic Γ) (base : vertical L ∈ Γ)
    {Ω : Type*} (proj : ℍ → Ω) (fiber : ∀ z w, proj z = proj w → ∃ g ∈ Γ, g • z = w) :
    InjOn (fun p : ℝ × ℝ => proj (point p.1 p.2)) (rectangle L) := by
  rintro ⟨s,r⟩ ⟨⟨hs,hs'⟩,hr⟩ ⟨t,q⟩ ⟨⟨ht,ht'⟩,hq⟩ eq
  change 0 ≤ s at hs
  change 0 ≤ t at ht
  change s < L at hs'
  change t < L at ht'
  obtain ⟨g,hg,v⟩ := fiber (point s r) (point t q) eq
  obtain ⟨n,hn⟩ := embedded ref sys base hg (in_tube (abs_le.mpr hr))
    (by rw [v]; exact in_tube (abs_le.mpr hq))
  rw [hn, vertical_point] at v
  have e := point_injective v
  have hL : 0 < L := hs.trans_lt hs'
  have lower : -1 < (n:ℝ) := by
    apply lt_of_mul_lt_mul_right _ hL.le
    linarith only [e.1, hs', ht]
  have upper : (n:ℝ) < 1 := by
    apply lt_of_mul_lt_mul_right _ hL.le
    linarith only [e.1, ht', hs]
  have l : -1 < n := by exact_mod_cast lower
  have u : n < 1 := by exact_mod_cast upper
  have z : n = 0 := by omega
  have a := e.1
  rw [z, Int.cast_zero, zero_mul, zero_add] at a
  exact Prod.ext a e.2

#print axioms injective
end
end Klein.Core.Cylinder
