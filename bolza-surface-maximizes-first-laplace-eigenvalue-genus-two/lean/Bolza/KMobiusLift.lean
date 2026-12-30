import KMobiusLiftMap

/-! # Branch equivalence lifts to a homeomorphism

Each normalized patch of the source has a continuous homogeneous
description in the target. The source is compact and the target
Hausdorff, so continuity of the inverse then follows from bijectivity.
-/
namespace Bolza.Geo.Mobius
open Quintic
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 18000

variable {m : Mobius} {P Q : Quintic} {s : ℂ} (h : m.Pulls P Q s)
include h in
theorem Pulls.send_continuous {Z : Type} [TopologicalSpace Z] {X Y W : Z → ℂ}
    (cx : Continuous X) (cy : Continuous Y) (cw : Continuous W)
    (nz : ∀ z, X z ≠ 0 ∨ Y z ≠ 0) (eq : ∀ z, W z ^ 2 = form P (X z) (Y z)) :
    Continuous (fun z => m.send Q s (X z) (Y z) (W z)) :=
  out_continuous Q (X:=fun z => m.numerator (X z) (Y z))
    (Y:=fun z => m.denominator (X z) (Y z)) (W:=fun z => s*W z)
    ((continuous_const.mul cx).add (continuous_const.mul cy))
    ((continuous_const.mul cx).add (continuous_const.mul cy)) (continuous_const.mul cw)
    (fun z => m.nonzero _ _ (nz z)) (fun z => h.equation (nz z) (eq z))

include h in
theorem Pulls.aff_cont :
    ContinuousOn (m.liftMap P Q s ∘ P.aff) (locusOf P.f) := by
  apply continuousOn_iff_continuous_restrict.mpr
  have e (t : locusOf P.f) : t.val.2^2 = form P t.val.1 1 := by
    rw [form_front]
    exact t.property
  have a := h.send_continuous (X:=fun t : locusOf P.f => t.val.1)
    (Y:=fun _ => 1) (W:=fun t => t.val.2)
    continuous_subtype_val.fst continuous_const continuous_subtype_val.snd
    (fun _ => Or.inr one_ne_zero) e
  refine a.congr fun t => ?_
  change _ = m.liftMap P Q s (P.aff t.val)
  exact (show m.liftMap P Q s (P.aff (t.val.1,t.val.2)) = _ by
    rw [← out_front,lift_out _ _ _ _ _ _ _ (Or.inr one_ne_zero) (e t)]).symm

include h in
theorem Pulls.inf_cont :
    ContinuousOn (m.liftMap P Q s ∘ P.inf) (locusOf P.rev) := by
  apply continuousOn_iff_continuous_restrict.mpr
  have e (t : locusOf P.rev) : t.val.2^2 = form P 1 t.val.1 := by
    rw [form_back]
    exact t.property
  have a := h.send_continuous (X:=fun _ : locusOf P.rev => 1)
    (Y:=fun t => t.val.1) (W:=fun t => t.val.2)
    continuous_const continuous_subtype_val.fst continuous_subtype_val.snd
    (fun _ => Or.inl one_ne_zero) e
  refine a.congr fun t => ?_
  change _ = m.liftMap P Q s (P.inf t.val)
  exact (show m.liftMap P Q s (P.inf (t.val.1,t.val.2)) = _ by
    rw [← out_back,lift_out _ _ _ _ _ _ _ (Or.inl one_ne_zero) (e t)]).symm

theorem lift_curve {P Q : Quintic} (m : Mobius) (h : m.act '' P.branch = Q.branch) :
    ∃ e : P.Curve ≃ₜ Q.Curve, ∀ y, abscissa Q (e y) = m.act (abscissa P y) := by
  obtain ⟨k,nz,pull⟩ := m.pull_exists h
  let charts : P.Charts Q.Curve :=
    ⟨Equiv.ofBijective (m.liftMap P Q k) (pull.bijective nz),pull.aff_cont,pull.inf_cont⟩
  exact ⟨charts.homeo,pull.abscissa_map⟩

#print axioms Pulls.aff_cont
#print axioms Pulls.inf_cont
#print axioms lift_curve
end
end Bolza.Geo.Mobius
