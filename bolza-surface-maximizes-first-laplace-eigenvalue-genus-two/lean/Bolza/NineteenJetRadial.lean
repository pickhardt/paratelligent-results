import NineteenJetPower

/-! # Radial recurrence for the real second derivatives

Let s be the squared disk radius. The two induction invariants for
a monomial H are its radial derivative and s times its Laplacian.
The factor of s allows the recurrence to hold at the origin. -/
namespace Bolza.Quasi.Lens.DiskMap
open scoped InnerProductSpace
open Radial
noncomputable section
set_option maxHeartbeats 2700000
set_option maxRecDepth 15000

variable {Z : ℂ → ℂ} {z : ℂ} (d : DiskMap Z z)
    (r : Option ℕ) (m : ℕ)

def M (n : ℕ) (w : ℂ) : ℝ := angular r m w * (‖w‖^2)^n

private def Invariant (n : ℕ) (g : ℂ) (l : ℝ) :=
    AtJet (fun p => M r m n (Z p)) ⟨M r m n z,g,l⟩ ∧
    ⟪g,d.G⟫_ℝ = (1-‖z‖^2)^2/2*((m:ℝ)+2*n)*M r m n z ∧
    l*‖z‖^2 = -(1-‖z‖^2)^2*(k m n:ℝ)*M r m n z

private theorem step (n : ℕ) {g : ℂ} {l : ℝ} (p : d.Invariant r m n g l) :
    ∃ g', d.Invariant r m (n+1) g' (-(1-‖z‖^2)^2*(k m (n+1):ℝ)*M r m n z) := by
  obtain ⟨a,h,b⟩ := p
  have q := chartRules.mul a d.radial
  have e (w : ℂ) : M r m (n+1) w = M r m n w * ‖w‖^2 := by
    rw [M,M,pow_succ,mul_assoc]
  refine ⟨M r m n z • d.G + ‖z‖^2 • g,?_,?_,?_⟩
  · simp only [e]
    convert q using 1
    simp only [Jet.mul,Jet.mk.injEq,true_and]
    rw [h]
    unfold k at b ⊢
    push_cast at b ⊢
    linarith only [b]
  · rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,d.inner_G,h,e]
    push_cast
    ring
  · rw [e]
    ring

private theorem all (n : ℕ) : ∃ g l, d.Invariant r m n g l := by
  induction n with
  | zero =>
    obtain ⟨g,jet,inr⟩ := d.angularJet r m
    refine ⟨g,0,?_,?_,?_⟩
    · simpa [M] using jet
    · simpa [M] using inr
    · simp [k]
  | succ n ih =>
    obtain ⟨g,l,p⟩ := ih
    obtain ⟨g',q⟩ := d.step r m n p
    exact ⟨g',_,q⟩

include d in
theorem term (n : ℕ) :
    ∃ g, AtJet (fun p => M r m (n+1) (Z p))
      ⟨M r m (n+1) z,g,-(1-‖z‖^2)^2*(k m (n+1):ℝ)*M r m n z⟩ := by
  obtain ⟨g,l,p⟩ := d.all r m n
  obtain ⟨g',q⟩ := d.step r m n p
  exact ⟨g',q.1⟩

include d in
theorem polynomial (j a : ℤ) (n : ℕ) :
    ∃ g, AtJet (fun p => angular r m (Z p)*expansion j m a n (‖Z p‖^2))
      ⟨angular r m z*expansion j m a n (‖z‖^2),g,
        -(1-‖z‖^2)^2*angular r m z*lap j m a n (‖z‖^2)⟩ := by
  induction n with
  | zero =>
    obtain ⟨g,u,_⟩ := d.angularJet r m
    have h := chartRules.mul u (AtJet.constant (coeff j m a 0))
    refine ⟨(coeff j m a 0) • g,?_⟩
    simpa [Jet.mul,expansion,lap] using h
  | succ n ih =>
    obtain ⟨g,p⟩ := ih
    obtain ⟨g',q⟩ := d.term r m n
    have h := chartRules.add p (chartRules.mul (AtJet.constant (coeff j m a (n+1))) q)
    refine ⟨g+(coeff j m a (n+1)) • g',?_⟩
    have e (w : ℂ) : angular r m w*expansion j m a (n+1) (‖w‖^2) =
        angular r m w*expansion j m a n (‖w‖^2)+coeff j m a (n+1)*M r m (n+1) w := by
      rw [expansion,M]
      ring
    simp only [e]
    convert h using 1
    simp only [Jet.add,Jet.mul,Jet.mk.injEq,true_and,smul_zero,add_zero]
    rw [lap,inner_zero_left]
    unfold M
    ring

#print axioms polynomial
end
end Bolza.Quasi.Lens.DiskMap
