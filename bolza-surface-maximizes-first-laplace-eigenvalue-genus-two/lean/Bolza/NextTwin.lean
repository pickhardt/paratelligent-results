import NextTraceBase

/-! # The paired embeddings and their residues

In the basis 1, √2 the constant coefficient of a product is the product
of the two constant coefficients modulo two. For complex coefficients
we retain the residues of both components. A product of two off-diagonal
entries with matching component residues has both residues zero. -/

namespace Bolza.Quasi.Mirrors.Oct
noncomputable section
set_option maxHeartbeats 1800000

section Quadratic
variable {x x' y y' : ℝ} {r s : ℤ}

theorem Quad.congr (h : Quad x x' r) (e : r % 2 = s % 2) : Quad x x' s := by
  obtain ⟨m,n,a,b,c⟩ := h
  exact ⟨m,n,a,b,c.trans e⟩

theorem Quad.add (h : Quad x x' r) (k : Quad y y' s) :
    Quad (x+y) (x'+y') (r+s) := by
  obtain ⟨m,n,rfl,rfl,p⟩ := h
  obtain ⟨u,v,rfl,rfl,q⟩ := k
  refine ⟨m+u,n+v,?_,?_,?_⟩
  · push_cast; ring
  · push_cast; ring
  · omega

theorem Quad.neg (h : Quad x x' r) : Quad (-x) (-x') (-r) := by
  obtain ⟨m,n,rfl,rfl,p⟩ := h
  refine ⟨-m,-n,?_,?_,?_⟩
  · push_cast; ring
  · push_cast; ring
  · omega

theorem Quad.mul (h : Quad x x' r) (k : Quad y y' s) :
    Quad (x*y) (x'*y') (r*s) := by
  obtain ⟨m,n,rfl,rfl,p⟩ := h
  obtain ⟨u,v,rfl,rfl,q⟩ := k
  have e : root^2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨m*u+2*(n*v),m*v+n*u,?_,?_,?_⟩
  · push_cast
    linear_combination (n : ℝ)*v * e
  · push_cast
    linear_combination (n : ℝ)*v * e
  · have a : (m*u)%2 = (r*s)%2 := by
      rw [Int.mul_emod m u,p,q,← Int.mul_emod]
    omega

end Quadratic

section Complex
variable {z z' w w' : ℂ} {r s t u : ℤ}

theorem Twin.congr (h : Twin z z' r s) (e : r%2 = t%2) (f : s%2 = u%2) :
    Twin z z' t u := ⟨h.1.congr e,h.2.congr f⟩

theorem Twin.add (h : Twin z z' r s) (k : Twin w w' t u) :
    Twin (z+w) (z'+w') (r+t) (s+u) :=
  ⟨h.1.add k.1,h.2.add k.2⟩

theorem Twin.neg (h : Twin z z' r s) : Twin (-z) (-z') (-r) (-s) :=
  ⟨h.1.neg,h.2.neg⟩

theorem Twin.mul (h : Twin z z' r s) (k : Twin w w' t u) :
    Twin (z*w) (z'*w') (r*t-s*u) (r*u+s*t) := by
  simp only [Twin,Complex.mul_re,Complex.mul_im,sub_eq_add_neg]
  exact ⟨(h.1.mul k.1).add (h.2.mul k.2).neg,(h.1.mul k.2).add (h.2.mul k.1)⟩

theorem Twin.star (h : Twin z z' r s) : Twin (star z) (star z') r (-s) :=
  ⟨h.1,h.2.neg⟩
end Complex

private theorem scale_twin :
    Twin ((root-1:ℝ) : ℂ) ((-root-1:ℝ) : ℂ) (-1) 0 := by
  simp only [Twin,Complex.ofReal_re,Complex.ofReal_im]
  constructor
  · refine ⟨-1,1,?_,?_,rfl⟩ <;> push_cast <;> ring
  · exact ⟨0,0,by simp,by simp,rfl⟩

theorem product_twins {a b a' b' c d c' d' : ℂ}
    (h : Admissible a b a' b') (k : Admissible c d c' d') :
    Twin (first (root-1) a b c d) (first (-root-1) a' b' c' d') 1 0 ∧
    ∃ r, Twin (second a b c d) (second a' b' c' d') r r := by
  obtain ⟨r,p⟩ := h.off
  obtain ⟨s,q⟩ := k.off
  constructor
  · have t := (h.diag.mul k.diag).add ((scale_twin.mul p).mul q.star)
    exact t.congr (by ring_nf; omega) (by ring_nf; rfl)
  · have t := (h.diag.mul q).add (p.mul k.diag.star)
    exact ⟨s+r,t.congr (by ring_nf) (by ring_nf)⟩

#print axioms Quad.add
#print axioms Quad.neg
#print axioms Quad.mul
#print axioms Twin.add
#print axioms Twin.mul
#print axioms Twin.star
#print axioms product_twins
end
end Bolza.Quasi.Mirrors.Oct
