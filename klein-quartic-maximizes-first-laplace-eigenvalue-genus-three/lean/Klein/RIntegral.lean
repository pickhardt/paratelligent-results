import RSeven

/-! Simultaneous evaluation of integral elements at the three real
embeddings of the cubic trace field. -/
namespace Klein.Stability.Tiles.Triangulation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2850000
set_option maxRecDepth 29000

def IntegralCubic (f : ℝ → ℝ) : Prop :=
  ∃ a b c : ℤ, ∀ x : ℝ, cubic x = 0 → f x = (a:ℝ)+b*x+c*x^2

namespace IntegralCubic
variable {f g : ℝ → ℝ}

theorem add (hf : IntegralCubic f) (hg : IntegralCubic g) :
    IntegralCubic (fun x => f x + g x) := by
  obtain ⟨a,b,c,h⟩ := hf
  obtain ⟨p,q,r,k⟩ := hg
  refine ⟨a+p,b+q,c+r,fun x hx => ?_⟩
  simp only [h x hx,k x hx]
  push_cast
  ring

theorem sub (hf : IntegralCubic f) (hg : IntegralCubic g) :
    IntegralCubic (fun x => f x - g x) := by
  obtain ⟨a,b,c,h⟩ := hf
  obtain ⟨p,q,r,k⟩ := hg
  refine ⟨a-p,b-q,c-r,fun x hx => ?_⟩
  simp only [h x hx,k x hx]
  push_cast
  ring

theorem mul (hf : IntegralCubic f) (hg : IntegralCubic g) :
    IntegralCubic (fun x => f x * g x) := by
  obtain ⟨a,b,c,h⟩ := hf
  obtain ⟨p,q,r,k⟩ := hg
  refine ⟨a*p+(b*r+c*q)-c*r,a*q+b*p+2*(b*r+c*q)-c*r,
    a*r+b*q+c*p-(b*r+c*q)+3*c*r,fun x hx => ?_⟩
  simp only [h x hx,k x hx]
  push_cast
  unfold cubic at hx
  linear_combination ((c:ℝ)*r*x+(b:ℝ)*r+(c:ℝ)*q-(c:ℝ)*r) * hx

theorem sq (hf : IntegralCubic f) : IntegralCubic (fun x => f x ^ 2) := by
  simpa only [pow_two] using hf.mul hf

theorem X : IntegralCubic (fun x => x) :=
  ⟨0,1,0,fun x _ => by simp⟩

theorem const (n : ℤ) : IntegralCubic (fun _ => (n:ℝ)) :=
  ⟨n,0,0,fun x _ => by simp⟩

theorem one : IntegralCubic (fun _ => 1) := by simpa using const 1
theorem two : IntegralCubic (fun _ => 2) := by simpa using const 2

end IntegralCubic

theorem cubic_roots : ∃ e u v : ℝ, cubic e = 0 ∧ cubic u = 0 ∧ cubic v = 0 ∧
    1 < e ∧ -1 < u ∧ u < 0 ∧ v < -1 := by
  have h : Continuous cubic := by unfold cubic; fun_prop
  obtain ⟨e,he,ep⟩ := intermediate_value_Icc (show (1.2:ℝ) ≤ 1.3 by norm_num) h.continuousOn
    (show (0:ℝ) ∈ Set.Icc (cubic 1.2) (cubic 1.3) by norm_num [cubic])
  obtain ⟨u,hu,up⟩ := intermediate_value_Icc' (show (-0.5:ℝ) ≤ -0.4 by norm_num) h.continuousOn
    (show (0:ℝ) ∈ Set.Icc (cubic (-0.4)) (cubic (-0.5)) by norm_num [cubic])
  obtain ⟨v,hv,vp⟩ := intermediate_value_Icc (show (-1.9:ℝ) ≤ -1.7 by norm_num) h.continuousOn
    (show (0:ℝ) ∈ Set.Icc (cubic (-1.9)) (cubic (-1.7)) by norm_num [cubic])
  exact ⟨e,u,v,ep,up,vp,lt_of_lt_of_le (by norm_num) he.1,lt_of_lt_of_le (by norm_num) hu.1,
    lt_of_le_of_lt hu.2 (by norm_num),lt_of_le_of_lt hv.2 (by norm_num)⟩

#print axioms IntegralCubic.add
#print axioms IntegralCubic.sub
#print axioms IntegralCubic.mul
#print axioms IntegralCubic.sq
#print axioms IntegralCubic.X
#print axioms IntegralCubic.const
#print axioms IntegralCubic.one
#print axioms IntegralCubic.two
#print axioms cubic_roots

end
end Klein.Stability.Tiles.Triangulation
