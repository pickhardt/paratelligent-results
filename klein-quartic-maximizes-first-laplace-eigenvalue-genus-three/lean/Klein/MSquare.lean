import Mathlib.Topology.Homotopy.Lifting

/-! A homotopy whose endpoints can move. The lift of its last edge
has both endpoints prescribed by the lifts of the two side paths. -/
namespace Klein.RelativeLift
open scoped unitInterval
noncomputable section
set_option Elab.async false
variable {U V : Type} [TopologicalSpace U] [TopologicalSpace V] {π : U → V}

theorem square (cov : IsCoveringMap π) (H : C(I × I, V))
    (bottom left right : C(I,U))
    (b : ∀ z, H (0,z) = π (bottom z))
    (l : ∀ z, H (z,0) = π (left z))
    (r : ∀ z, H (z,1) = π (right z))
    (l₀ : bottom 0 = left 0) (r₀ : bottom 1 = right 0) :
    ∃ top : C(I,U), (∀ z, π (top z) = H (1,z)) ∧
      top 0 = left 1 ∧ top 1 = right 1 := by
  let W := cov.liftHomotopy H bottom b
  have over (z : I × I) : π (W z) = H z :=
    congrFun (cov.liftHomotopy_lifts H bottom b) z
  have side (a : I) (f : C(I,U)) (h : ∀ z, H (z,a) = π (f z))
      (h₀ : bottom a = f 0) : W (1,a) = f 1 := by
    have e : (fun z => W (z,a)) = f := by
      apply cov.eq_of_comp_eq (W.continuous.comp (continuous_id.prodMk continuous_const)) f.continuous
        _ (0:I) ((cov.liftHomotopy_zero H bottom b a).trans h₀)
      exact funext (fun z => (over (z,a)).trans (h z))
    exact congrFun e 1
  exact ⟨⟨fun z => W (1,z), W.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun z => over (1,z),side 0 left l l₀,side 1 right r r₀⟩

#print axioms square
end
end Klein.RelativeLift
