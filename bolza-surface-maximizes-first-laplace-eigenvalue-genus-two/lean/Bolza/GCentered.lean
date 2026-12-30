import WCarry
import SeventeenShortest

/-! # Transport of the centered disk atlas -/
namespace Bolza.Quasi.Surface
noncomputable section
set_option Elab.async false

theorem transported_centered {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (u : Y → ℂ → Y) (d : Tube.Centered u) :
    Tube.Centered (transported e u) where
  op x := by
    obtain ⟨v,hv,h⟩ := d.op (e x)
    refine ⟨v.transHomeomorph e.symm,hv,?_⟩
    funext z
    exact congrArg e.symm (congrFun h z)
  center x := by rw [transported,d.center,e.symm_apply_apply]
  move x z hz := by
    obtain ⟨t,ht,h⟩ := d.move (e x) z hz
    refine ⟨t,ht,fun y hy => ?_⟩
    simp only [transported,e.apply_symm_apply,h y hy]
  onto := by
    obtain ⟨x,hx⟩ := d.onto
    refine ⟨e.symm x,fun y => ?_⟩
    obtain ⟨z,hz,h⟩ := hx (e y)
    exact ⟨z,hz,by rw [transported,e.apply_symm_apply,h,e.symm_apply_apply]⟩

#print axioms transported_centered
end
end Bolza.Quasi.Surface
