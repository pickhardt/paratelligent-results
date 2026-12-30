import KMobiusProduct

/-! # Transformation of the homogeneous branch sextic

The pullback of each projective branch factor differs from the source
factor by a nonzero scalar. Their product gives the constant square
needed in the hyperelliptic lift, including maps that interchange a
finite branch point with infinity.
-/
namespace Bolza.Geo.Mobius
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option maxRecDepth 18000

theorem pull_line (m : Mobius) (t : Option ℂ) :
    ∃ k : ℂ, k ≠ 0 ∧ ∀ x y : ℂ,
      branchLine (m.act t) (m.a*x+m.b*y) (m.c*x+m.d*y) = k * branchLine t x y := by
  cases t with
  | none =>
    by_cases h : m.c = 0
    · have nz : m.d ≠ 0 := by
        intro q
        exact m.det (by simp [h,q])
      exact ⟨m.d,nz,fun x y => by simp [act,project,h,branchLine]⟩
    · refine ⟨-(m.a*m.d-m.b*m.c) / m.c,div_ne_zero (neg_ne_zero.mpr m.det) h,fun x y => ?_⟩
      simp only [act,project,if_neg h,branchLine]
      field_simp
      ring
  | some r =>
    by_cases h : m.c*r + m.d = 0
    · have nz : m.c ≠ 0 := by
        intro q
        have e : m.d = 0 := by simpa [q] using h
        exact m.det (by simp [q,e])
      refine ⟨m.c,nz,fun x y => ?_⟩
      simp only [act,project,if_pos h,branchLine]
      linear_combination y * h
    · refine ⟨(m.a*m.d-m.b*m.c) / (m.c*r+m.d),div_ne_zero m.det h,fun x y => ?_⟩
      simp only [act,project,if_neg h,branchLine]
      field_simp
      ring

private theorem root_nonzero {k : ℂ} (h : k ≠ 0) : ∃ s : ℂ, s ≠ 0 ∧ s^2 = k := by
  obtain ⟨s,e⟩ := (Quintic.Horner.one.step 0).root (-k)
  have a : s^2 = k := by simpa [sq,← sub_eq_add_neg,sub_eq_zero] using e
  exact ⟨s,fun n => h (by rw [← a,n];norm_num),a⟩

theorem sextic {P Q : Quintic} (m : Mobius) (h : m.act '' P.branch = Q.branch) :
    ∃ s : ℂ, s ≠ 0 ∧ ∀ z : ℂ, m.c*z+m.d ≠ 0 →
      (m.c*z+m.d)^6 * Q.f ((m.a*z+m.b)/(m.c*z+m.d)) = s^2 * P.f z := by
  classical
  obtain ⟨S,hs,ps⟩ := P.branch_factors
  obtain ⟨T,ht,qt⟩ := Q.branch_factors
  have sets : S.image m.act = T := by
    apply Finset.coe_injective
    rw [Finset.coe_image,hs,ht,h]
  choose k nz pull using m.pull_line
  obtain ⟨s,n,e⟩ := root_nonzero (Finset.prod_ne_zero_iff.mpr
    (show ∀ r ∈ S, k r ≠ 0 from fun r _ => nz r))
  refine ⟨s,n,fun z hz => ?_⟩
  rw [← qt _ _ hz,← sets,Finset.prod_image m.act_bijective.1.injOn,e]
  have q (r : Option ℂ) :
      branchLine (m.act r) (m.a*z+m.b) (m.c*z+m.d) = k r * branchLine r z 1 := by
    simpa only [mul_one] using pull r z 1
  simp only [q,Finset.prod_mul_distrib,ps z 1 one_ne_zero,one_pow,one_mul,div_one]

#print axioms pull_line
#print axioms sextic
end
end Bolza.Geo.Mobius
