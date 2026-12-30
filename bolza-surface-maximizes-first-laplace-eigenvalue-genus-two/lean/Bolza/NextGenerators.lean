import NextTraceBase
import NextProjectiveBase

/-! # Integral matrices for all eight side pairings

The axial and diagonal translations have off-diagonal coefficients
2 + √2 and (1 + √2)(1 − i), respectively. A quarter turn multiplies
the off-diagonal coefficient by −i in both embeddings. This preserves
the determinant conditions and exchanges the two parity tests. -/
namespace Bolza.Quasi.Mirrors.Oct
open Complex (I)
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 13000
local notation "A" => ((1+root : ℝ):ℂ)
local notation "A'" => ((1-root : ℝ):ℂ)
local notation "u" => (Triangle.a:ℂ)

private theorem rt : root^2 = 2 := Real.sq_sqrt (by norm_num)

private theorem change_sign {x y : ℝ} {r : ℤ} (h : Quad x y r) : Quad (-x) (-y) r := by
  obtain ⟨m,n,rfl,rfl,hm⟩ := h
  refine ⟨-m,-n,?_,?_,by omega⟩ <;> push_cast <;> ring

private theorem quarter_twin {b b' : ℂ} {r : ℤ} (h : Twin b b' r r) :
    Twin (-I*b) (-I*b') r r := by
  simpa [Twin] using And.intro h.2 (change_sign h.1)

private theorem quarter_det {t : ℝ} {a b : ℂ} (h : unimod t a b) :
    unimod t a (-I*b) := by
  simpa [unimod,norm_mul] using h

private theorem axial_det (t : ℝ) (h : t^2 = 2) :
    unimod (t-1) ((1+t:ℝ):ℂ) ((2+t:ℝ):ℂ) := by
  simp only [unimod,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  linear_combination -(t+2)*h

private theorem oblique_det (t : ℝ) (h : t^2 = 2) :
    unimod (t-1) ((1+t:ℝ):ℂ) (((1+t:ℝ):ℂ)*(1-I)) := by
  simp only [unimod,Complex.sq_norm,Complex.normSq_apply]
  simp
  linear_combination -(2*t+1)*h

private theorem fixed_diag : Twin A A' 1 0 := by
  simp only [Twin,Complex.ofReal_re,Complex.ofReal_im]
  constructor
  · exact ⟨1,1,by norm_num,by norm_num,by decide⟩
  · exact ⟨0,0,by norm_num,by norm_num,by decide⟩

private def Candidate (j : Fin 8) : Prop :=
  ∃ b b' : ℂ, Admissible A b A' b' ∧ u*b = A*dir j

private theorem axis : Candidate 0 := by
  refine ⟨((2+root:ℝ):ℂ),((2-root:ℝ):ℂ),
    ⟨fixed_diag,⟨0,?_⟩,axial_det root rt,?_⟩,?_⟩
  · simp only [Twin,Complex.ofReal_re,Complex.ofReal_im]
    constructor
    · exact ⟨2,1,by norm_num,by norm_num,by decide⟩
    · exact ⟨0,0,by norm_num,by norm_num,by decide⟩
  · simpa only [← sub_eq_add_neg] using axial_det (-root) (by rw [neg_sq,rt])
  · have r : 1 + Triangle.a^2 = root := by
      rw [show Triangle.a^2 = Triangle.b from Real.sq_sqrt Triangle.b_bounds.1.le]
      unfold Triangle.b root
      ring
    rw [dir0]
    exact_mod_cast (show Triangle.a*(2+root) = (1+root)*((1+Triangle.a^2)*Triangle.a) by
      rw [r]
      linear_combination -Triangle.a*rt)

private theorem oblique : Candidate 1 := by
  refine ⟨A*(1-I),A'*(1-I),⟨fixed_diag,⟨1,?_⟩,oblique_det root rt,?_⟩,?_⟩
  · have d := fixed_diag.1
    simpa [Twin] using And.intro d (change_sign d)
  · simpa only [← sub_eq_add_neg] using oblique_det (-root) (by rw [neg_sq,rt])
  · rw [dir1]
    ring

private theorem quarter {j k : Fin 8} (h : Candidate j)
    (e : dir k = -I*dir j) : Candidate k := by
  obtain ⟨b,b',p,d⟩ := h
  obtain ⟨r,hr⟩ := p.off
  refine ⟨-I*b,-I*b',⟨p.diag,⟨r,quarter_twin hr⟩,quarter_det p.det,quarter_det p.alt⟩,?_⟩
  rw [e]
  linear_combination -I*d

private theorem candidates (j : Fin 8) : Candidate j := by
  have h2 : Candidate 2 := quarter axis (spin_twice (dir 0))
  have h3 : Candidate 3 := quarter oblique (spin_twice (dir 1))
  have h4 : Candidate 4 := quarter h2 (spin_twice (dir 2))
  have h5 : Candidate 5 := quarter h3 (spin_twice (dir 3))
  have h6 : Candidate 6 := quarter h4 (spin_twice (dir 4))
  have h7 : Candidate 7 := quarter h5 (spin_twice (dir 5))
  fin_cases j
  · exact axis
  · exact oblique
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

theorem generator (j : Fin 8) :
    ∃ b b' : ℂ, Admissible A b A' b' ∧ ∀ z : ℂ, eval A b z = move j z := by
  obtain ⟨b,b',ok,e⟩ := candidates j
  refine ⟨b,b',ok,?_⟩
  intro z
  have c : star A = A := Complex.conj_ofReal _
  have g : u*star b = A*star (dir j) := by
    simpa only [star_mul',c,show star u = u from Complex.conj_ofReal _] using congrArg star e
  have nz : A ≠ 0 := by
    exact_mod_cast (by unfold root; positivity : 1+root ≠ 0)
  rw [eval,e,g,c,move,shift,← mul_add,show A*star (dir j)*z + A = A*(1+star (dir j)*z) by ring]
  exact mul_div_mul_left _ _ nz

#print axioms generator
end
end Bolza.Quasi.Mirrors.Oct
