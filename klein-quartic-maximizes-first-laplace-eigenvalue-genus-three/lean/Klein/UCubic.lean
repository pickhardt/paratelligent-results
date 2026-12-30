import RGroup

/-! Reduction at the ramified prime. Evaluating the integral power basis at
two gives the residue in ZMod 7. The converse divisibility statement follows
from the quotient of P(X)-P(2) by X-2. -/
namespace Klein.Stability.Tiles.Triangulation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2850000
set_option maxRecDepth 29000

open Hurwitz

def residue (f : ℝ → ℝ) : ZMod 7 := by
  classical
  exact if h : IntegralCubic f then
    (h.choose : ZMod 7) + 2 * h.choose_spec.choose + 4 * h.choose_spec.choose_spec.choose
  else 0

variable {f g : ℝ → ℝ}

theorem residue_eq (hf : IntegralCubic f) (a b c : ℤ)
    (e : f eta = (a:ℝ)+b*eta+c*eta^2) :
    residue f = (a:ZMod 7) + 2*b + 4*c := by
  rw [residue,dif_pos hf]
  have d := cubic_unique eta_spec.1 (hf.choose-a) (hf.choose_spec.choose-b)
    (hf.choose_spec.choose_spec.choose-c) (by
      push_cast
      linear_combination e - hf.choose_spec.choose_spec.choose_spec eta eta_spec.1)
  rw [←sub_eq_zero.mp d.1,←sub_eq_zero.mp d.2.1,←sub_eq_zero.mp d.2.2]

theorem residue_congr (hf : IntegralCubic f) (hg : IntegralCubic g) (e : f eta = g eta) :
    residue f = residue g := by
  have h := hg.choose_spec.choose_spec.choose_spec eta eta_spec.1
  exact (residue_eq hf _ _ _ (e.trans h)).trans (residue_eq hg _ _ _ h).symm

theorem residue_add (hf : IntegralCubic f) (hg : IntegralCubic g) :
    residue (fun x => f x + g x) = residue f + residue g := by
  have s := hf.add hg
  obtain ⟨a,b,c,h⟩ := hf
  obtain ⟨p,q,r,k⟩ := hg
  rw [residue_eq ⟨a,b,c,h⟩ _ _ _ (h eta eta_spec.1),
      residue_eq ⟨p,q,r,k⟩ _ _ _ (k eta eta_spec.1),
      residue_eq s (a+p) (b+q) (c+r) (by
        rw [h eta eta_spec.1,k eta eta_spec.1]
        push_cast
        ring)]
  push_cast
  ring

theorem residue_sub (hf : IntegralCubic f) (hg : IntegralCubic g) :
    residue (fun x => f x - g x) = residue f - residue g := by
  have s := hf.sub hg
  obtain ⟨a,b,c,h⟩ := hf
  obtain ⟨p,q,r,k⟩ := hg
  rw [residue_eq ⟨a,b,c,h⟩ _ _ _ (h eta eta_spec.1),
      residue_eq ⟨p,q,r,k⟩ _ _ _ (k eta eta_spec.1),
      residue_eq s (a-p) (b-q) (c-r) (by
        rw [h eta eta_spec.1,k eta eta_spec.1]
        push_cast
        ring)]
  push_cast
  ring

theorem residue_mul (hf : IntegralCubic f) (hg : IntegralCubic g) :
    residue (fun x => f x * g x) = residue f * residue g := by
  have s := hf.mul hg
  obtain ⟨a,b,c,h⟩ := hf
  obtain ⟨p,q,r,k⟩ := hg
  rw [residue_eq ⟨a,b,c,h⟩ _ _ _ (h eta eta_spec.1),
      residue_eq ⟨p,q,r,k⟩ _ _ _ (k eta eta_spec.1),
      residue_eq s (a*p+(b*r+c*q)-c*r) (a*q+b*p+2*(b*r+c*q)-c*r)
        (a*r+b*q+c*p-(b*r+c*q)+3*c*r) (by
        rw [h eta eta_spec.1,k eta eta_spec.1]
        push_cast
        have he := eta_spec.1
        unfold cubic at he
        linear_combination ((c:ℝ)*r*eta+(b:ℝ)*r+(c:ℝ)*q-(c:ℝ)*r) * he)]
  push_cast
  have h7 : (7 : ZMod 7) = 0 := by decide
  linear_combination - ((b:ZMod 7)*r + c*q + c*r) * h7

theorem residue_X : residue (fun x => x) = 2 := by
  simpa using residue_eq IntegralCubic.X 0 1 0 (by simp)

theorem residue_const (n : ℤ) : residue (fun _ => (n:ℝ)) = n := by
  simpa using residue_eq (IntegralCubic.const n) n 0 0 (by simp)

theorem residue_one : residue (fun _ => 1) = 1 := by simpa using residue_const 1
theorem residue_two : residue (fun _ => 2) = 2 := by simpa using residue_const 2
theorem residue_zero : residue (fun _ => 0) = 0 := by simpa using residue_const 0

theorem IntegralCubic.zero : IntegralCubic (fun _ => 0) := by simpa using IntegralCubic.const 0

theorem IntegralCubic.neg (hf : IntegralCubic f) : IntegralCubic (fun x => -f x) := by
  simpa using IntegralCubic.zero.sub hf

theorem residue_neg (hf : IntegralCubic f) : residue (fun x => -f x) = -residue f := by
  simpa [residue_zero] using residue_sub IntegralCubic.zero hf

theorem residue_sq (hf : IntegralCubic f) :
    residue (fun x => f x ^ 2) = residue f ^ 2 := by
  simpa only [pow_two] using residue_mul hf hf

theorem residue_t : residue Hurwitz.t = 5 := by
  unfold Hurwitz.t
  rw [residue_sub (IntegralCubic.X.sq.add IntegralCubic.X) IntegralCubic.one,
    residue_add IntegralCubic.X.sq IntegralCubic.X,residue_sq IntegralCubic.X,residue_X,residue_one]
  decide

theorem residue_factor (hf : IntegralCubic f) : residue (fun x => (x-2)*f x) = 0 := by
  rw [residue_mul (IntegralCubic.X.sub IntegralCubic.two) hf,
    residue_sub IntegralCubic.X IntegralCubic.two,residue_X,residue_two,sub_self,zero_mul]

theorem divisible (hf : IntegralCubic f) (hz : residue f = 0) :
    ∃ g : ℝ → ℝ, IntegralCubic g ∧ f eta = (eta-2)*g eta := by
  obtain ⟨a,b,c,h⟩ := hf
  have v := h eta eta_spec.1
  rw [residue_eq ⟨a,b,c,h⟩ a b c v] at hz
  have d : (7:ℤ) ∣ a+2*b+4*c := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).mp
    push_cast
    exact hz
  obtain ⟨m,hm⟩ := d
  have e := congrArg (fun n : ℤ => (n:ℝ)) hm
  dsimp only at e
  push_cast at e
  refine ⟨fun x => ((b+2*c-4*m:ℤ):ℝ)+(c-3*m:ℤ)*x+(-m:ℤ)*x^2,
    ⟨b+2*c-4*m,c-3*m,-m,fun _ _ => rfl⟩,?_⟩
  rw [v]
  push_cast
  have he := eta_spec.1
  unfold cubic at he
  linear_combination e + m * he

#print axioms residue_mul
#print axioms residue_t
#print axioms residue_factor
#print axioms divisible

end
end Klein.Stability.Tiles.Triangulation
