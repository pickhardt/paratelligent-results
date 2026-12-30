import RealMonicHarmonic
import RealRiemann

/-!
Only a smooth Hodge decomposition is used here. Riemann–Roch counts
the holomorphic summand, and its identification with the two monic
differentials follows from the measured Gram matrix. Stokes is tested
with one exact form and one exact form plus an antiholomorphic form.
Taking the two summands separately yields both derivative identities.
-/
namespace Bolza.Geo
open PeriodSym.Curve MeasureTheory
open scoped InnerProductSpace
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
variable {ρ : Point → ℝ}

structure SmoothHodge (d : Density ρ) (del : functions →ₗ[ℂ] Forms ρ) : Prop where
  decomposition :
    ∃ hol : Submodule ℂ (Forms ρ), ∃ forms : Set (Forms ρ),
      Module.finrank ℂ hol = 2 ∧
      (∀ i, d.mode i ∈ hol) ∧
      (∀ w v : functions, ∀ y ∈ hol,
        wedge (del v,del (functions.conjugation v) + y)
          (del w,del (functions.conjugation w)) = 0) ∧
      Dense forms ∧
      (∀ x ∈ forms, ∃ w : functions, ∃ y ∈ hol, x = del w + y)

namespace Density

theorem space_eq (d : Density ρ) (hol : Submodule ℂ (Forms ρ))
    (rank : Module.finrank ℂ hol = 2) (hm : ∀ i, d.mode i ∈ hol) : d.space = hol := by
  letI : FiniteDimensional ℂ hol :=
    FiniteDimensional.of_finrank_pos (by rw [rank]; decide)
  apply Submodule.eq_of_le_of_finrank_eq _ (d.rank.trans rank.symm)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact hm i

end Density

namespace SmoothHodge
variable {d : Density ρ} {del : functions →ₗ[ℂ] Forms ρ} (H : SmoothHodge d del)
include H

theorem dense : Dense {x : Forms ρ | ∃ w : functions, ∃ y ∈ d.space, x = del w + y} := by
  obtain ⟨hol,forms,hr,hm,_,hd,hh⟩ := H.decomposition
  rw [d.space_eq hol hr hm]
  exact hd.mono (fun x hx => hh x hx)

theorem orthogonal (i : Fin 2) (w : functions) : ⟪d.mode i,del w⟫_ℂ = 0 := by
  obtain ⟨hol,_,_,hm,hs,_⟩ := H.decomposition
  simpa only [wedge,map_zero,zero_add,inner_zero_right,zero_sub,neg_eq_zero]
    using hs w 0 _ (hm i)

theorem stokes (w v : functions) :
    ⟪del (functions.conjugation v),del w⟫_ℂ =
      ⟪del (functions.conjugation w),del v⟫_ℂ := by
  obtain ⟨hol,_,_,_,hs,_⟩ := H.decomposition
  simpa only [wedge,add_zero,sub_eq_zero] using hs v w 0 hol.zero_mem

#print axioms Density.space_eq
#print axioms dense
#print axioms orthogonal
#print axioms stokes
end SmoothHodge
end
end Bolza.Geo
