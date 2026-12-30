import PContour
import IChartProjection
import IGreenCharts
import HChosen
import NaturalChart
import NaturalRegular

/-! # Local potentials on a disk of the compactified curve

In either algebraic patch a lifted disk defines a curve germ. On the
ordinary locus its abscissa agrees locally with the actual affine
coordinate. The six exceptional points have isolated preimages because
the disk is locally injective.
-/
namespace Bolza.Geo.UniformDisk
open Quintic PeriodSym.Curve GeoProducts Filter Topology Metric
open scoped ContDiff
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3800000
set_option maxRecDepth 17000

variable (b : UniformDisk Quintic.base)
  (o : Crossing.OrdinaryProjection Quintic.base b.cover) (x : Quintic.base.Curve)
  {t : ℂ}

private theorem regular_punctured (ht : t ∈ ball (0:ℂ) 1) :
    ∀ᶠ z in 𝓝[≠] t, P (abscissa (basePoint (b.cover x z))) ≠ 0 := by
  let bad : Set base.Curve := insert none ((fun u => base.aff (u,0)) '' {u | base.f u = 0})
  have fin : bad.Finite := (((base.horner.count base.simple).1).image _).insert none
  obtain ⟨S,hs,hi⟩ := b.centered.move.locally_injective b.centered.op x t ht
  let E := S ∩ b.cover x ⁻¹' bad
  have fe : E.Finite := by
    have sub : b.cover x '' E ⊆ bad := by
      rintro _ ⟨u,hu,rfl⟩
      exact hu.2
    exact (fin.subset sub).of_finite_image (hi.mono Set.inter_subset_left)
  have avoid : (E \ {t})ᶜ ∈ 𝓝 t := by
    apply (fe.diff.isClosed.isOpen_compl.mem_nhds)
    simp
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hs,
    eventually_nhdsWithin_of_eventually_nhds avoid,self_mem_nhdsWithin] with z zs ze zt
  have good : b.cover x z ∉ bad := fun h => ze ⟨⟨zs,h⟩,zt⟩
  cases k : b.cover x z with
  | none => exact (good (by rw [k]; exact Set.mem_insert _ _)).elim
  | some q =>
    change base.f q.val.1 ≠ 0
    intro e
    have y : q.val.2 = 0 := sq_eq_zero_iff.mp (q.property.trans e)
    apply good
    rw [k]
    refine Set.mem_insert_of_mem _ ⟨q.val.1,e,?_⟩
    rw [←y]
    exact base.aff_eq _ q.property

include o

private theorem disk_germ (ht : t ∈ ball (0:ℂ) 1) :
    ∃ g : CurveGerm, g.t = t ∧
      g.point =ᶠ[𝓝 t] (basePoint ∘ b.cover x) := by
  rcases SharedDisk.charts rfl b.centered (o.forward b.centered) x t ht with
    ⟨u,v,hu,hv,e⟩ | ⟨u,v,hu,hv,_,e⟩
  · refine ⟨⟨false,t,u,v,hu,hv,e.mono fun _ h => h.1⟩,rfl,?_⟩
    exact e.mono fun _ h => h.2.1.symm
  · refine ⟨⟨true,t,u,v,hu,hv,e.mono fun _ h => h.1⟩,rfl,?_⟩
    exact e.mono fun _ h => h.2.1.symm

omit o in
private theorem affine_agree (g : CurveGerm) :
    ∀ᶠ z in 𝓝 g.t, P (abscissa (g.point z)) ≠ 0 →
      AnalyticAt ℂ g.abscissa z ∧
      g.abscissa =ᶠ[𝓝 z] (fun u => abscissa (g.point u)) := by
  filter_upwards [Natural.regular_germ g] with z h
  intro nz
  obtain ⟨ha,_,eq⟩ := h nz
  refine ⟨ha,?_⟩
  filter_upwards [eq] with u hu
  rw [hu,Function.comp_apply,LocalX.chart,basePoint_aff _ (LocalX.equation _ nz _)]
  rfl

theorem ordinary_near (ht : t ∈ ball (0:ℂ) 1) :
    ∀ᶠ z in 𝓝[≠] t, P (abscissa (basePoint (b.cover x z))) ≠ 0 ∧
      AnalyticAt ℂ (fun u => abscissa (basePoint (b.cover x u))) z := by
  obtain ⟨g,rfl,eq⟩ := b.disk_germ o x ht
  filter_upwards [b.regular_punctured x ht,
    eventually_nhdsWithin_of_eventually_nhds (affine_agree g),
    eventually_nhdsWithin_of_eventually_nhds (eventually_eventually_nhds.mpr eq)]
    with z nz h q
  obtain ⟨ha,ea⟩ := h (by rw [q.self_of_nhds]; exact nz)
  refine ⟨nz,ha.congr (ea.trans ?_)⟩
  exact q.mono fun _ hu => congrArg abscissa hu

theorem closed_pull (ht : t ∈ ball (0:ℂ) 1) {α : TangentForm}
    (h : LocallyExact (fun _ => 1) α) :
    ∃ F : ℂ → ℂ, ContDiffAt ℝ ∞ F t ∧ ∀ᶠ z in 𝓝 t,
      P (abscissa (basePoint (b.cover x z))) ≠ 0 → ∀ v : ℂ,
        fderiv ℝ F z v = α (basePoint (b.cover x z))
          (deriv (fun u => abscissa (basePoint (b.cover x u))) z * v) := by
  obtain ⟨g,rfl,eq⟩ := b.disk_germ o x ht
  obtain ⟨F,hF,hp⟩ := h g
  refine ⟨F,hF,?_⟩
  filter_upwards [hp,affine_agree g,eventually_eventually_nhds.mpr eq] with z f a q
  intro nz v
  have n : P (abscissa (g.point z)) ≠ 0 := by rw [q.self_of_nhds]; exact nz
  have agree : g.abscissa =ᶠ[𝓝 z] (fun u => abscissa (basePoint (b.cover x u))) :=
    (a n).2.trans (q.mono fun _ hu => congrArg abscissa hu)
  rw [← f n v,agree.deriv_eq,q.self_of_nhds]
  simp

#print axioms ordinary_near
#print axioms closed_pull
end
end Bolza.Geo.UniformDisk
