import NineteenActionLp

/-! # The raw Gram symmetries on the surface

The square of the order-eight rotation induces the two opposite
quarter turns. Its sum with its inverse separates the frequencies.
-/
namespace Bolza.Quasi.Mirrors
open MeasureTheory
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

private theorem rotation {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (R : K ≃ₗᵢ[ℝ] K) (x y : K) (a : ℝ) (aa : a^2 = 1/2)
    (hx : R x = a • x+r • y) (hy : R y = (-r) • x+a • y) :
    R (R x) = (2*a*r) • y ∧ R (R y) = (-(2*a*r)) • x ∧
    R x + R.symm x = (2*a) • x ∧ R y + R.symm y = (2*a) • y := by
  have map (u v : ℝ) :
      R (u • x+v • y) = (u*a + v*(-r)) • x + (u*r + v*a) • y := by
    rw [map_add,map_smul,map_smul,hx,hy,smul_add,smul_add,smul_smul,smul_smul,
      smul_smul,smul_smul,add_smul,add_smul]
    abel
  have rx : R (R x) = (2*a*r) • y := by
    rw [hx,map,show a*a + r*(-r) = 0 by linarith only [aa,rr],
      show a*r + r*a = 2*a*r by ring,zero_smul,zero_add]
  have ry : R (R y) = (-(2*a*r)) • x := by
    rw [hy,map,show -r*a + a*(-r) = -(2*a*r) by ring,
      show -r*r + a*a = 0 by linarith only [aa,rr],zero_smul,add_zero]
  refine ⟨rx,ry,R.injective ?_,R.injective ?_⟩
  · rw [map_add,rx,R.apply_symm_apply,map_smul,hx,smul_add,smul_smul,smul_smul,
      show 2*a*a = 1 by linarith only [aa],one_smul,add_comm]
  · rw [map_add,ry,R.apply_symm_apply,map_smul,hy,smul_add,smul_smul,smul_smul,
      show 2*a*a = 1 by linarith only [aa],one_smul,show 2*a*(-r) = -(2*a*r) by ring]

variable {X : Type} [MeasurableSpace X] {μ : Measure X} (a : Frame μ)

def tAction {p : Fin 3 → Lp ℝ 2 μ} (h : Law a p T) : TAction p where
  A := a.pull 1
  B := a.pull 2
  a₀ := h.same 1 0 1 (fun _ => rfl)
  a₁ := h.neg 1 1 0 (fun _ => rfl)
  a₂ := h.same 1 2 2 (fun _ => rfl)
  b₀ := h.neg 2 0 2 (fun _ => rfl)

def eAction {p : Fin 2 → Lp ℝ 2 μ} (h : Law a p E) : EAction p where
  A := a.pull 1
  B := a.pull 2
  c := -(1/2)
  s := e
  a₀ := h.same 1 0 0 (fun _ => rfl)
  a₁ := h.neg 1 1 1 (fun _ => rfl)
  unit := ee
  nonzero := by unfold e; positivity
  mirror := h.mix 2 0 0 1 _ _ (fun _ => rfl)

def uAction {p : Fin 4 → Lp ℝ 2 μ} (h : Law a p U) : UAction p := by
  have q₁ := rotation (a.pull 1) (p 0) (p 1) r rr (h.mix 1 0 0 1 r r (fun _ => rfl))
    (h.mix 1 1 0 1 (-r) r (fun _ => rfl))
  have q₃ := rotation (a.pull 1) (p 2) (p 3) (-r) (by rw [neg_sq,rr])
    (h.mix 1 2 2 3 (-r) r (fun _ => rfl))
    (h.mix 1 3 2 3 (-r) (-r) (fun _ => rfl))
  rw [show 2*r*r = 1 by linarith only [rr],one_smul,neg_smul,one_smul] at q₁
  rw [show 2*(-r)*r = -1 by linarith only [rr],neg_neg,neg_smul,one_smul,one_smul,
    mul_neg] at q₃
  exact ⟨(a.pull 1).trans (a.pull 1),a.pull 2,a.pull 1,2*r,c,s,
    q₁.1,q₁.2.1,q₃.2.1,q₃.1,by unfold r; positivity,
    q₁.2.2.1,q₁.2.2.2,q₃.2.2.1,q₃.2.2.2,cs,hs,
    h.mix 2 0 0 2 c s (fun _ => rfl)⟩

#print axioms tAction
#print axioms eAction
#print axioms uAction
end
end Bolza.Quasi.Mirrors
