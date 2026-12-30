import RArea
import RTurn
import RTransfer
import ProjTurnGap
import OPair

/-! # Independence of the first eigenvalue from the model

A change of branch coordinates transports the eigenbasis. For two
uniformizations of the same curve the two Schwarz inequalities identify
the centered disks up to rotations. Their areas coincide and their
Rayleigh tests have the same values. -/
namespace Bolza.Geo
open Quasi Quasi.Surface MeasureTheory Filter Topology
open scoped Bolza.Crossing
noncomputable section
attribute [local instance] Crossing.Uniformized.prob
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 34000

private theorem local_tests {X : Type} [MeasurableSpace X] {p q : X → ℂ → X}
    (e : ∀ x z, z ∈ Tube.unitDisk → p x z = q x z) (ν : Measure X) :
    Tube.testValues ν (Tube.scaled p) ⊆ Tube.testValues ν (Tube.scaled q) := by
  rintro _ ⟨F,G,h,f,g,k,pos,rfl⟩
  refine ⟨F,G,?_,f,g,k,pos,rfl⟩
  intro x
  have eq : (fun z => F (Tube.scaled q x z)) =ᶠ[𝓝 (0:ℂ)] (fun z => F (Tube.scaled p x z)) := by
    have c : ContinuousAt (fun z : ℂ => z/2) 0 := by fun_prop
    have o : Tube.unitDisk ∈ 𝓝 ((fun z : ℂ => z/2) 0) := by
      simp only [zero_div]
      exact Metric.ball_mem_nhds _ one_pos
    filter_upwards [c.preimage_mem_nhds o] with z hz using congrArg F (e x _ hz).symm
  exact ⟨(h x).1.congr_of_eventuallyEq eq,(h x).2.congr_of_eventuallyEq eq⟩

theorem same_gap {P : Quintic} (b t : UniformDisk P)
    (ob : Crossing.OrdinaryProjection P b.cover) (ot : Crossing.OrdinaryProjection P t.cover) :
    Tube.firstGap t.ν t.cover = Tube.firstGap b.ν b.cover := by
  obtain ⟨a,ha,e⟩ := uniform_turn b t ob ot
  have k : ∀ x z, z ∈ Tube.unitDisk → t.cover x z = turnCharts b.cover a x z := e
  rw [equal_area b t a ha e,← turn_gap (p:=b.cover) ha]
  exact congrArg sInf (Set.Subset.antisymm (local_tests k _) (local_tests (fun x z hz => (k x z hz).symm) _))

theorem UniformDisk.value {P : Quintic} (b : UniformDisk P)
    (u : DiskBasis (area b.ν) b.cover) : u.lam 0 = Tube.firstGap b.ν b.cover :=
  let M : Crossing.Uniformized P.moduli := ⟨P,rfl,b.ν,b.prob,b.cover,b.centered,b.charts⟩
  Crossing.DiskOps.first (M:=M) u.spectralData

theorem same_eigenvalue {P Q : Quintic} (b : UniformDisk P) (t : UniformDisk Q)
    (u : DiskBasis (area b.ν) b.cover) (v : DiskBasis (area t.ν) t.cover)
    (ob : Crossing.OrdinaryProjection P b.cover) (ot : Crossing.OrdinaryProjection Q t.cover)
    (e : Q.moduli = P.moduli) : v.lam 0 = u.lam 0 := by
  obtain ⟨r,w,hr,hw⟩ := transfer_basis t v ot e
  rw [← hw,r.value w,b.value u]
  exact same_gap b r ob hr

#print axioms same_gap
#print axioms same_eigenvalue
end
end Bolza.Geo
