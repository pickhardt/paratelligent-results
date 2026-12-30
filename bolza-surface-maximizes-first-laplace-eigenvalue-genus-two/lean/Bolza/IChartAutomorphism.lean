import IChartCoordinates
import IChartContinuation

/-! # Disk rotations for all biholomorphisms of the Bolza curve

A biholomorphic self-map is expressed in ambient coordinates in the
two algebraic patches. The analytic changes of parameter lift it and
its inverse to disk germs. Compactness forces both to be rotations.
Only the equations of the covering charts at their centers are needed.
-/
namespace Bolza.Geo
open PeriodSym.Curve GeoProducts Quintic DiskCharts Filter Topology Metric Crossing
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 18000

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X} (c : Tube.Centered p)
    (e : Point ≃ X)
include c

namespace DiskLift

def through (e : Point ≃ X) (g : Point → Point) (x : X) := e (g (e.symm x))

theorem lifts (w : ∀ y, Written (e.symm ∘ p y))
    {g : Point → Point} (k : ∀ q, AnalyticLiftAt g q) :
    DiskMap.Lifts p (through e g) := by
  intro x
  obtain ⟨j,U,b,H⟩ := (w x).map (k _)
  let y := through e g x
  have mid : Coordinates j ((e.symm ∘ p y) 0) (U 0) := by
    have q := H.self_of_nhds
    rw [Function.comp_apply,Function.comp_apply,c.center] at q
    rw [Function.comp_apply,c.center]
    unfold y through
    rwa [Equiv.symm_apply_apply]
  obtain ⟨A,a,r,L⟩ := (w y).in_patch mid
  obtain ⟨E,o,d⟩ := c.op y
  have I : Set.InjOn (p y) E.source := d ▸ E.injOn
  have P : ∀ᶠ z in 𝓝 (0:ℂ), (A z).2^2 = equation j (A z).1 :=
    L.mono fun _ h => (value h).1
  have R : ∀ᶠ z in 𝓝 (0:ℂ), p y z = (e ∘ read j) ((A z).1,(A z).2) := by
    filter_upwards [L] with z hz
    have f := congrArg e (value hz).2
    rw [Function.comp_apply,Equiv.apply_symm_apply] at f
    exact f
  have Q : ∀ᶠ z in 𝓝 (0:ℂ), (U z).2^2 = equation j (U z).1 :=
    H.mono fun _ h => (value h).1
  obtain ⟨Z,f,i,m⟩ := Parameter.change
    (P := equation j) (L := e ∘ read j)
    (u := fun z => (A z).1) (v := fun z => (A z).2)
    (U := fun z => (U z).1) (V := fun z => (U z).2)
    (E.open_source.mem_nhds o) I (analyticAt_fst.comp a) (analyticAt_snd.comp a) P R
    (analytic j _) (simple j _) (analyticAt_fst.comp b) (analyticAt_snd.comp b) Q
    (congrArg Prod.fst r.symm) (congrArg Prod.snd r.symm)
  refine ⟨Z,f,i,?_⟩
  filter_upwards [m,H] with z h s
  exact (congrArg e (value s).2).trans h.symm

end DiskLift

variable [T2Space X] [CompactSpace X]

theorem disk_rotations {velocity : Point → ℂ → ℂ}
    (h : ∀ x z, z ∈ ball (0:ℂ) 1 →
      Front (fun u => e.symm (p (e x) u)) (velocity x) z ∨
      Back (fun u => e.symm (p (e x) u)) (velocity x) z)
    (g : Point ≃ Point) (hg : Biholomorphic g) (x : Point) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ ∀ z ∈ ball (0:ℂ) 1,
      g (e.symm (p (e x) z)) = e.symm (p (e (g x)) (a*z)) := by
  have w (y : X) : DiskLift.Written (e.symm ∘ p y) := by
    have H := h (e.symm y) 0 (mem_ball_self one_pos)
    rw [Equiv.apply_symm_apply] at H
    exact DiskLift.of_charts H
  have L := DiskLift.lifts c e w (g := g) (fun q => (hg q).1)
  have R := DiskLift.lifts c e w (g := g.symm) (fun q => (hg q).2)
  have i : Function.LeftInverse (DiskLift.through e g.symm) (DiskLift.through e g) := by
    intro y
    simp [DiskLift.through]
  obtain ⟨a,k,b⟩ := DiskMap.global c L R i (e x)
  refine ⟨a,k,fun z hz => ?_⟩
  simpa only [DiskLift.through,Equiv.symm_apply_apply] using congrArg e.symm (b z hz)

#print axioms disk_rotations
end
end Bolza.Geo
