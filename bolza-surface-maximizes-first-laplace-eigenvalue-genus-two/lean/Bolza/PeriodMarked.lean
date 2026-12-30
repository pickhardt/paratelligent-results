import PeriodQuantitative

/-! Quantitative inversion for marked Hodge planes. A given plane has
at most one inverse in the closed ball. Equality of the unmarked
curves alone does not imply uniqueness of that inverse. -/
namespace Bolza.PC
open PeriodHodge
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

variable {H U V W B X : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (d : PeriodHodge.Surface H U V W)

theorem plane_injective : Function.Injective d.model.periodPlane := by
  intro y z eq
  have val (i j : Fin 2) : d.model.cup (d.model.eta j) (d.model.col i y) =
      d.model.cup (d.model.eta j) (d.model.col i z) := by
    have mem : d.model.periodColumn y i ∈ d.model.periodPlane z := by
      rw [← eq]
      exact Submodule.subset_span ⟨i,rfl⟩
    have a := (d.model.mem_plane_iff _ _).mp mem j
    fin_cases i <;> simpa [PeriodHodge.periodColumn,Pi.single_apply] using a
  have vanish (i : Fin 2) : ‖d.model.col i (y-z)‖^2 = 0 := by
    have hm : d.model.col i (y-z) ∈ d.model.K := ⟨Symmetric.read i (y-z),rfl⟩
    rw [d.parseval _ hm, map_sub,map_sub,map_sub,val i 0,val i 1,sub_self,sub_self]
    norm_num
  have t := d.model.frob (y-z)
  rw [vanish,vanish,add_zero] at t
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp t))

namespace Setting
variable {d} [CompleteSpace U] (p : Setting d B X)

theorem realized {h : H} (hh : ‖h‖ ≤ 0.033) :
    p.deformation.atlas.periods (p.deformation.deform h) = d.model.periodPlane (d.model.F h) :=
  (p.deformation.realization.marking p.torelli).realized p.engine.disk hh

theorem marked (s : B) {a : Parameters}
    (t : Terminal p.ref a (p.deformation.atlas.periods s)) :
    ∃ h : H, ‖h‖ < 0.032845 ∧
      p.deformation.atlas.periods (p.deformation.deform h) = p.deformation.atlas.periods s ∧
      p.deformation.atlas.forget (p.deformation.deform h) = p.deformation.atlas.forget s ∧
      ∀ k : H, ‖k‖ ≤ 0.033 →
        p.deformation.atlas.periods (p.deformation.deform k) = p.deformation.atlas.periods s →
        k = h := by
  let m := p.ref.source.monic
  have plane : m.plane a.C = p.deformation.atlas.periods s :=
    t.endpoint.plane d size_lower (p.pairing.cup s) (p.deformation.atlas.rank s)
  have iso : CupIsotropic (m.plane a.C) := plane.symm ▸ p.pairing.cup s
  obtain ⟨h,hh,e,u⟩ := p.engine.inverse m a size_lower iso
  have ht := d.frame.monic_target_bound m a.enclosed size_lower iso
  have graph := (d.frame.monic_target_plane m a.enclosed size_lower iso).trans plane
  have tight := p.engine.core.tight hh.le (by change ‖d.model.F h‖^2 ≤ _; rw [e]; exact ht)
  have target := (p.realized hh.le).trans ((congrArg d.model.periodPlane e).trans graph)
  refine ⟨h,tight,target,p.deformation.atlas.equal p.torelli _ _ target,?_⟩
  intro k hk hk'
  exact u k hk (plane_injective d ((p.realized hk).symm.trans (hk'.trans graph.symm)))

#print axioms plane_injective
#print axioms marked
end Setting
end
end Bolza.PC
