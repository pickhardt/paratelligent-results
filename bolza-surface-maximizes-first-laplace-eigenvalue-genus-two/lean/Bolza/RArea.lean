import HChosen
import ProjTurnDisk

/-! # Uniqueness of area under changes of angular coordinates

On an injective patch, both measures integrate the same disk density.
The patch can be taken inside the open unit disk, so values of either
projection outside that disk play no role. Compactness reduces global
equality to finitely many such comparisons.
-/
namespace Bolza.Geo
open MeasureTheory Filter Topology Set Metric Quasi.Surface
open scoped Bolza.Crossing
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

private theorem chart_area_patch {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    {p q : X → ℂ → X} {μ ν : Measure X} (c : Tube.Centered p)
    (hp : ∀ x, Disk.Chart μ (p x)) (hq : ∀ x, Disk.Chart ν (q x))
    (e : ∀ x z, z ∈ Tube.unitDisk → p x z = q x z)
    (x : X) : ∃ U ∈ 𝓝 x, μ.restrict U = ν.restrict U := by
  obtain ⟨v,hv,ev⟩ := c.op x
  let S := v.source ∩ Tube.unitDisk
  have os : IsOpen S := v.open_source.inter isOpen_ball
  have hs : 0 ∈ S := ⟨hv,mem_ball_self one_pos⟩
  have nb := v.image_mem_nhds hv (os.mem_nhds hs)
  rw [ev,c.center] at nb
  refine ⟨p x '' S,nb,?_⟩
  ext A hA
  let T := p x ⁻¹' A ∩ S
  have ht : MeasurableSet T := ((hp x).meas hA).inter os.measurableSet
  have sub : T ⊆ Tube.unitDisk := fun _ h => h.2.2
  have inj : InjOn (p x) S := by rw [← ev]; exact v.injOn.mono inter_subset_left
  have a : InjOn (p x) T := inj.mono inter_subset_right
  have k : EqOn (p x) (q x) T := fun z hz => e x z (sub hz)
  have b : InjOn (q x) T := by
    intro z hz w hw eq
    exact a hz hw ((k hz).trans (eq.trans (k hw).symm))
  have im : p x '' T = A ∩ p x '' S := by
    ext y
    constructor
    · rintro ⟨z,⟨h₁,h₂⟩,rfl⟩
      exact ⟨h₁,z,h₂,rfl⟩
    · rintro ⟨h,z,hz,rfl⟩
      exact ⟨z,⟨h,hz⟩,rfl⟩
  rw [Measure.restrict_apply hA,Measure.restrict_apply hA,← im,(hp x).area _ ht sub a,
    k.image_eq,(hq x).area _ ht sub b]

theorem equal_area {P : Quintic} (b t : UniformDisk P) (a : P.Curve → ℂ)
    (ha : ∀ x, ‖a x‖ = 1)
    (e : ∀ x z, z ∈ Tube.unitDisk → t.cover x z = b.cover x (a x*z)) :
    t.ν = b.ν := by
  choose U h eq using chart_area_patch t.centered t.charts (chart_turn ha b.charts) e
  obtain ⟨s,cover⟩ := CompactSpace.elim_nhds_subcover U h
  exact Measure.ext_of_biUnion_eq_univ (s:=U) s.countable_toSet cover fun x _ => eq x

#print axioms equal_area
end
end Bolza.Geo
