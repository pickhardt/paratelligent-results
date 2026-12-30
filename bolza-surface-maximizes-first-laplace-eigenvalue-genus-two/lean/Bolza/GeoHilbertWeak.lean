import GeoHilbertRaw
import PeriodHodgeDeformation

/-! Smooth testing characterizes weak closedness in the completed model.
Both halves of the exact differential converge simultaneously, since
conjugation acts continuously on the Dirichlet completion. -/
namespace Bolza.GeoHilbert.Raw
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
variable {H U A : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [CompleteSpace U]
    [AddCommGroup A] [Module ℂ A] (r : Raw U A)
    (M : H →ₗ[ℝ] U →ₗ[ℝ] U) (commute : ∀ h x y, ⟪M h y,x⟫_ℂ = ⟪M h x,y⟫_ℂ)

theorem exact_dense (w : r.W) :
    (r.smooth.data.del w, r.smooth.data.del (r.smooth.data.J w)) ∈
      closure (Set.range fun a => (r.del a,r.del (r.j a))) := by
  let F : r.W → U × U := fun t => (r.smooth.data.del t, r.smooth.data.del (r.smooth.data.J t))
  have h : Continuous F := r.smooth.data.del.continuous.prodMk
    (r.smooth.data.del.continuous.comp r.smooth.data.J.continuous)
  refine closure_minimal (t := F ⁻¹' closure (Set.range fun a => (r.del a,r.del (r.j a))))
    ?_ (isClosed_closure.preimage h) (r.dense w)
  rintro _ ⟨a,rfl⟩
  exact subset_closure ⟨a, Prod.ext (r.del_toW a).symm (r.bar_toW a).symm⟩

theorem weakClosed_iff (x : U × U) :
    (r.smooth.data.surface M commute).WeakClosed x ↔
      ∀ a : A, ⟪r.del (r.j a),x.1⟫_ℂ = ⟪x.2,r.del a⟫_ℂ := by
  change (∀ w : r.W, ⟪r.smooth.data.del (r.smooth.data.J w),x.1⟫_ℂ =
    ⟪x.2,r.smooth.data.del w⟫_ℂ) ↔ _
  constructor
  · intro h a
    simpa only [r.bar_toW, r.del_toW] using h (r.toW a)
  · intro h w
    have c : IsClosed {y : U × U | ⟪y.2,x.1⟫_ℂ = ⟪x.2,y.1⟫_ℂ} :=
      isClosed_eq (continuous_snd.inner continuous_const) (continuous_const.inner continuous_fst)
    apply closure_minimal _ c (r.exact_dense w)
    rintro _ ⟨a,rfl⟩
    exact h a

#print axioms exact_dense
#print axioms weakClosed_iff
end
end Bolza.GeoHilbert.Raw
