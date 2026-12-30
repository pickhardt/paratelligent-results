import UPlace

/-! A bound at all three real embeddings leaves only three possible
elements of the cubic integer ring. A coarse coefficient box controls
the error when evaluating at rational centers of the root intervals. -/
namespace Klein.Stability.Tiles.Triangulation.Hurwitz
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 29000

private theorem shift_embedding {a b c x y R : ℝ} (h : |a + b*x + c*x^2| ≤ R)
    (e : |y-x| ≤ 0.001) (m : |y+x| ≤ 4) :
    |a + b*y + c*y^2| ≤ R + (0.001*|b| + 0.004*|c|) := by
  rw [show a + b*y + c*y^2 =
      a + b*x + c*x^2 + (b*(y-x)+c*((y-x)*(y+x))) by ring]
  refine (abs_add_le _ _).trans (add_le_add h ((abs_add_le _ _).trans ?_))
  rw [abs_mul,abs_mul,abs_mul]
  have d : |y-x| * |y+x| ≤ 0.004 := by
    exact (mul_le_mul e m (abs_nonneg _) (by norm_num)).trans (by norm_num)
  rw [mul_comm (0.001:ℝ),mul_comm (0.004:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left e (abs_nonneg b))
    (mul_le_mul_of_nonneg_left d (abs_nonneg c))

theorem house_all {f : ℝ → ℝ} (h : IntegralCubic f)
    (b : ∀ x, cubic x = 0 → |f x| ≤ 1.69) :
    (∀ x, cubic x = 0 → f x = 0) ∨ (∀ x, cubic x = 0 → f x = 1) ∨
    (∀ x, cubic x = 0 → f x = -1) := by
  obtain ⟨a,d,c,k⟩ := h
  obtain ⟨e,u,v,he,hu,hv,ep,ul,ur,vn⟩ := cubic_roots
  obtain ⟨be,bu,bv⟩ := root_bounds he hu hv ep ul ur vn
  have m (x : ℝ) (hx : cubic x = 0) : |(a:ℝ)+d*x+c*x^2| ≤ 1.69 := by
    rw [← k x hx]
    exact b x hx
  obtain ⟨_,hd,hc⟩ := short_box be bu bv a d c ((m e he).trans (by norm_num))
    ((m u hu).trans (by norm_num)) ((m v hv).trans (by norm_num))
  have err : 0.001 * |(d:ℝ)| + 0.004 * |(c:ℝ)| ≤ 0.012 := by
    have D : |(d:ℝ)| ≤ 4 := by exact_mod_cast hd
    have C : |(c:ℝ)| ≤ 2 := by exact_mod_cast hc
    linarith only [D,C]
  have e1 : |1000000*a + 1247000*d + 1555009*c| ≤ 1702000 := by
    have t := abs_le.mp (shift_embedding (m e he) (y:=1.247)
      (by rw [abs_le]; constructor <;> linarith only [be])
      (by rw [abs_le]; constructor <;> linarith only [be]))
    have r : |1000000*(a:ℝ) + 1247000*d + 1555009*c| ≤ 1702000 := by
      rw [abs_le]
      constructor <;> linarith only [t,err]
    exact_mod_cast r
  have u1 : |1000000*a + (-445000)*d + 198025*c| ≤ 1702000 := by
    have t := abs_le.mp (shift_embedding (m u hu) (y:=-0.445)
      (by rw [abs_le]; constructor <;> linarith only [bu])
      (by rw [abs_le]; constructor <;> linarith only [bu]))
    have r : |1000000*(a:ℝ) + (-445000)*d + 198025*c| ≤ 1702000 := by
      rw [abs_le]
      constructor <;> linarith only [t,err]
    exact_mod_cast r
  have v1 : |1000000*a + (-1802000)*d + 3247204*c| ≤ 1702000 := by
    have t := abs_le.mp (shift_embedding (m v hv) (y:=-1.802)
      (by rw [abs_le]; constructor <;> linarith only [bv])
      (by rw [abs_le]; constructor <;> linarith only [bv]))
    have r : |1000000*(a:ℝ) + (-1802000)*d + 3247204*c| ≤ 1702000 := by
      rw [abs_le]
      constructor <;> linarith only [t,err]
    exact_mod_cast r
  rw [abs_le] at e1 u1 v1 hd hc
  have short : d = 0 ∧ c = 0 ∧ (a = 0 ∨ a = 1 ∨ a = -1) := by
    have d2 : -1 ≤ d ∧ d ≤ 1 := by omega
    have c2 : -1 ≤ c ∧ c ≤ 1 := by omega
    obtain ⟨dl,du⟩ := d2
    obtain ⟨cl,cu⟩ := c2
    interval_cases d <;> interval_cases c <;> omega
  obtain ⟨rfl,rfl,rfl|rfl|rfl⟩ := short
  · left; intro x hx; simp [k x hx]
  · right; left; intro x hx; simp [k x hx]
  · right; right; intro x hx; simp [k x hx]

theorem house {f : ℝ → ℝ} (h : IntegralCubic f)
    (b : ∀ x, cubic x = 0 → |f x| ≤ 1.69) :
    f eta = 0 ∨ f eta = 1 ∨ f eta = -1 := by
  rcases house_all h b with u | u | u
  · exact .inl (u eta eta_spec.1)
  · exact .inr (.inl (u eta eta_spec.1))
  · exact .inr (.inr (u eta eta_spec.1))

#print axioms house_all
#print axioms house
end
end Klein.Stability.Tiles.Triangulation.Hurwitz

