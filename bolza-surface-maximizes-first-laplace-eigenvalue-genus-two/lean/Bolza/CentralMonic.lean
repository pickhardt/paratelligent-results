import RealDeRham

/-! Comparing monic periods in the basis used at the single pole with
the actual four basis paths of the central member of a period system. -/
namespace Bolza.Geo
open PC PC.Bilinear PeriodHodge MeasureTheory PeriodSym.Curve Filter Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

private def zeroParams : Parameters := ⟨0,0,0,by norm_num,by norm_num,by norm_num⟩

theorem base_pow (j : Fin 2) : Quintic.base.FirstKind (fun x => x^j.val) := by
  have e : Quintic.base = Quintic.target zeroParams := by
    suffices Quintic.base.f = (Quintic.target zeroParams).f by
      revert this
      generalize Quintic.base = u
      generalize Quintic.target zeroParams = v
      cases u; cases v; simp
    funext x
    simp [Quintic.base,Quintic.target,zeroParams,Parameters.poly]
  rw [e]
  exact Quintic.first (zeroParams.moving_form j)

variable (s : PeriodLaws) (b : SinglePole s.hom)

theorem PeriodLaws.central_monic (j : Fin 2) :
    rawPeriods b.basis (monic j.val) = (s.paths Quintic.base).period (fun x => x^j.val) := by
  refine Eq.trans ?_ (b.basis_read _)
  funext i
  let v := b.basis i
  have l : PC.MarkedCycles.RegularLoop Quintic.base.f v.x v.y :=
    ⟨v.diff,v.smooth,v.y_cont,v.closedX,v.closedY,v.equation,v.y_ne⟩
  refine Eq.trans ?_ (s.integrate _ _ (base_pow j) v.x v.y l).symm
  simp only [rawPeriods,monic,mul_div_assoc,v]

theorem PeriodLaws.central_mem (j : Fin 2) :
    b.meromorphic.data.reference.raw j ∈ (s.paths Quintic.base).plane := by
  change rawPeriods b.basis (monic j.val) ∈ _
  rw [s.central_monic b j]
  exact (s.paths Quintic.base).mem (base_pow j)

#print axioms PeriodLaws.central_mem
end
end Bolza.Geo
