import CentralMonic
import CentralTaylor

/-! At infinity the local parameter used by a first-kind form is
arbitrary. The two monic forms extend across the origin of this very
parameter. The single-pole bilinear identity then has zero residue. -/
namespace Bolza.Geo
open PC PC.Bilinear PeriodHodge Filter Topology
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6500

namespace InfinityChart
theorem LocalParameter.monic_extension {P : ℂ → ℂ × ℂ} {Q : ℂ × ℂ → ℂ}
    (h : LocalParameter P Q) (j : Fin 2) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧
      F =ᶠ[𝓝[≠] (0:ℂ)] differential P (monic j.val) := by
  let u (t : ℂ) := (P t).1
  let v (t : ℂ) := (P t).2
  have hu : AnalyticAt ℂ u 0 := analyticAt_fst.comp h.analytic
  have hv : AnalyticAt ℂ v 0 := analyticAt_snd.comp h.analytic
  have u₀ : u 0 = 0 := congrArg Prod.fst h.center
  have eq : ∀ᶠ t in 𝓝 (0:ℂ), v t ^ 2 = Quintic.base.rev (u t) := by
    filter_upwards [h.equation] with t ht
    rw [Quintic.base_rev]
    simp [u,v,ht,PeriodSym.Curve.P]
  obtain ⟨F,an,e⟩ := (base_pow j).infinity u v 0 hu hv eq u₀
  have nz : ∀ᶠ t in 𝓝 (0:ℂ), u t ^ 4 ≠ 1 :=
    (hu.continuousAt.pow 4).eventually_ne (by simp [u₀])
  refine ⟨F,an,?_⟩
  have z : Q (0,0) = 0 := by simpa only [h.center] using h.left.self_of_nhds
  have ev := ((e.and h.equation).and (h.left.and nz)).filter_mono
    (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ))
  filter_upwards [ev,self_mem_nhdsWithin] with t ht ht'
  obtain ⟨⟨hf,he⟩,hl,hn⟩ := ht
  have neu : u t ≠ 0 := by
    intro hy
    change (P t).1 = 0 at hy
    have hy' : (P t).2 = 0 := sq_eq_zero_iff.mp (by simp [he,hy])
    exact ht' (hl.symm.trans ((congrArg Q (Prod.ext hy hy')).trans z))
  have nev : v t ≠ 0 := by
    intro hy
    change v t ^ 2 = u t - u t ^ 5 at he
    rw [hy,zero_pow (by decide : (2:ℕ) ≠ 0),pow_succ] at he
    apply hn
    exact mul_right_cancel₀ neu ((sub_eq_zero.mp he.symm).symm.trans (one_mul _).symm)
  rw [hf nev neu]
  change (affineX P t)^j.val * deriv (affineX P) t / affineY P t =
    deriv (affineX P) t * ((affineX P t)^j.val / affineY P t)
  rw [mul_comm,mul_div_assoc]
end InfinityChart

theorem SinglePole.first_cross {c : IntegralHomology} (b : SinglePole c)
    (f : Diff) (hf : FirstForm f) (j : Fin 2) :
    Geo.cross (rawPeriods b.basis f) (b.meromorphic.data.reference.raw j) = 0 := by
  obtain ⟨reg,P,Q,h,ext⟩ := hf
  obtain ⟨a,_⟩ := InfinityChart.taylor ext
  obtain ⟨d,hd⟩ := InfinityChart.taylor (h.monic_extension j)
  have r := b.residue P Q h _ _ reg (monic_regular _ (finite_regular j.val)) a d ext
  have zero : d.order = 0 := hd
  have e : a.finiteResidue d = 0 := by
    unfold InfinityChart.Series.finiteResidue
    rw [Finset.Icc_eq_empty_of_lt (by omega)]
    exact Finset.sum_empty
  rw [e,mul_zero] at r
  exact r

#print axioms SinglePole.first_cross
end
end Bolza.Geo
