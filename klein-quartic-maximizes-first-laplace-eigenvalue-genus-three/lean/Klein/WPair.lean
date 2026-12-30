import WGauss
import WCoreDense

/-! # Integrals of products in the three divergence identities

The identities are proved by summing scalar L² pairings. We keep the
integrability proof alongside each integral equality to justify each
step, including sums with terms of either sign. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 37000

section
variable {X : Type} [MeasurableSpace X] {m : Measure X}

theorem pair (z w : RealL2 m) :
    normData m (fun x => z x * w x) ⟪z,w⟫ :=
  ⟨(Lp.memLp z).integrable_mul (Lp.memLp w),(innerL2 z w).symm⟩

variable {f h : X → ℝ} {u v : ℝ}

theorem plus (s : normData m f u) (t : normData m h v) :
    normData m (fun x => f x + h x) (u+v) :=
  ⟨s.1.add t.1,by rw [integral_add s.1 t.1,s.2,t.2]⟩

theorem minus (s : normData m f u) (t : normData m h v) :
    normData m (fun x => f x - h x) (u-v) :=
  ⟨s.1.sub t.1,by rw [integral_sub s.1 t.1,s.2,t.2]⟩

theorem twice (s : normData m f u) : normData m (fun x => 2*f x) (2*u) :=
  ⟨s.1.const_mul 2,by rw [integral_const_mul,s.2]⟩
end

theorem greenIntegral (z w : Raw) :
    normData μ (fun x =>
      (grad false z x * grad false w x + grad true z x * grad true w x) +
      (hes false false z x * valL w x + hes true true z x * valL w x))
      ((⟪grad false z,grad false w⟫ + ⟪grad true z,grad true w⟫) - ⟪delta z,valL w⟫) := by
  have h := plus (plus (pair (grad false z) (grad false w)) (pair (grad true z) (grad true w)))
    (plus (pair (hes false false z) (valL w)) (pair (hes true true z) (valL w)))
  refine ⟨h.1,h.2.trans ?_⟩
  change _ = _ - ⟪-hes false false z - hes true true z,valL w⟫
  rw [inner_sub_left,inner_neg_left]
  ring

theorem edgeIntegral (p q : EdgeL) :
    normData ν (fun x => p x * Dmul p x + q x * Dmul q x) (edgeForm p q) :=
  plus (pair p (Dmul p)) (pair q (Dmul q))

theorem fieldIntegral (z : Raw) :
    normData μ (fun x => valL z x * Cmul (valL z) x +
      2*(grad false z x * Xmul (valL z) x + grad true z x * Ymul (valL z) x))
      (⟪valL z,Cmul (valL z)⟫ +
        2*(⟪grad false z,Xmul (valL z)⟫ + ⟪grad true z,Ymul (valL z)⟫)) :=
  plus (pair (valL z) (Cmul (valL z)))
    (twice (plus (pair (grad false z) (Xmul (valL z))) (pair (grad true z) (Ymul (valL z)))))

theorem gradIntegral (z : Raw) :
    normData μ (fun x =>
      (grad false z x * Cmul (grad false z) x + grad true z x * Cmul (grad true z) x) +
      2*((hes false false z x * Xmul (grad false z) x + hes false true z x * Ymul (grad false z) x) +
        (hes true false z x * Xmul (grad true z) x + hes true true z x * Ymul (grad true z) x)))
      ((⟪grad false z,Cmul (grad false z)⟫ + ⟪grad true z,Cmul (grad true z)⟫) +
      2*((⟪hes false false z,Xmul (grad false z)⟫ + ⟪hes false true z,Ymul (grad false z)⟫) +
        (⟪hes true false z,Xmul (grad true z)⟫ + ⟪hes true true z,Ymul (grad true z)⟫))) :=
  plus (plus (pair (grad false z) (Cmul (grad false z))) (pair (grad true z) (Cmul (grad true z))))
    (twice (plus
      (plus (pair (hes false false z) (Xmul (grad false z)))
        (pair (hes false true z) (Ymul (grad false z))))
      (plus (pair (hes true false z) (Xmul (grad true z)))
        (pair (hes true true z) (Ymul (grad true z))))))

theorem Gauss.evaluate (a : Gauss) (F : VF)
    (c : ∀ i j z, ‖z‖ < 1 → ContDiffAt ℝ 1 (F i j) z)
    {f : Faces → ℝ} {q : Sides → ℝ} {u v : ℝ} (h : normData μ f u) (k : normData ν q v)
    (inside : ∀ᵐ x ∂μ, divAt (F x.1) x.2.val = f x)
    (outside : ∀ᵐ p ∂ν, flow F p false + flow F p true = q p) : u = v :=
  h.2.symm.trans ((integral_congr_ae inside).symm.trans
    ((a F c).trans ((integral_congr_ae outside).trans k.2)))

#print axioms greenIntegral
#print axioms fieldIntegral
#print axioms gradIntegral
#print axioms Gauss.evaluate
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken

