import TwentyRegular
import TwentySupport

/-! # Data for one active mirror

Only the two identified neighboring disks need to be compared. The
unweighted field and the radius are matched in a common mirror frame.
Inactive disks have vanishing weight on a neighborhood. -/
namespace Bolza.Quasi.Surface.Layout
open MeasureTheory Mirrors Lens Filter Topology Radial
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 15500
variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {centered : Tube.Centered p} {charts : ∀ x, Disk.Chart ν (p x)}
    (q : Layout ν p centered charts)

/-- One local coordinate comparison. The sign of the difference is
neighbor minus primary, as in the numerical mirror estimates. -/
def Reflection (t : Family) (b : Axes) (y : X) (j : Fin 6) (P : ℂ → ℝ) : Prop :=
  ∃ (a : Axes) (n : Neighbor) (Z : ℂ → ℂ) (d : DiskMap Z (side t (some n)).z)
      (W : ℂ → ℂ),
    d.G = n.radial ((1-‖(side t (some n)).z‖^2) • (side t (some n)).z) ∧
    W 0 = n.x.point ∧
    HasFDerivAt W (((1-‖n.x.point‖^2)/2 : ℝ) • n.x.turn.toContinuousLinearMap) 0 ∧
    (fun w => a.raw t (Z w) - P w) =ᶠ[𝓝 (0:ℂ)] transition n.x t ∘ W ∧
    ∀ᶠ w in 𝓝 (0:ℂ), let x := Tube.scaled p y w
      ‖Z w‖^2 = ‖q.point j x‖^2 ∧ a.raw t (Z w) = b.raw t (q.point j x)

def Fits (t : Family) (b : Axes) (y : X) (j : Fin 6) (P : ℂ → ℝ) :=
  ∃ (a : Axes) (o : Option Neighbor) (U A : ℂ → ℝ),
    Adjacent t a P U A o ∧ ∀ᶠ w in 𝓝 (0:ℂ), let x := Tube.scaled p y w
      q.term j x = A w ∧ q.term j x * b.raw t (q.point j x) = A w * U w

theorem fit (diff : ∀ (x : Bolza.Mirror.Transition ℝ) (t : Family),
      DifferentiableAt ℝ (transition x t) x.point)
    {t : Family} {b : Axes} {y : X} {j : Fin 6} {P : ℂ → ℝ} (c : q.Clean y)
    (a : y ∈ q.disk j '' Window.innerDisk → q.Reflection t b y j P) :
    q.Fits t b y j P := by
  by_cases h : y ∈ q.disk j '' Window.innerDisk
  · obtain ⟨e,n,Z,d,W,g,at0,tr,eq,r⟩ := a h
    have sep : ‖(side t (some n)).z‖^2 ≠ 0.17 := by
      have u := r.self_of_nhds.1
      rw [d.center,Tube.scaled,zero_div,centered.center] at u
      exact u.trans_ne (c j h).2
    refine ⟨e,some n,fun w => e.raw t (Z w),fun w => Radial.weight (Z w),?_,?_⟩
    · exact ⟨Z,d,rfl,rfl,⟨⟨W,at0,tr,diff n.x t,eq⟩⟩,sep,g⟩
    · filter_upwards [r,q.cap_germ c h] with w hw m
      dsimp only at hw m ⊢
      have f : Radial.weight (Z w) = Radial.weight (q.point j (Tube.scaled p y w)) := by
        rw [Radial.weight,Radial.weight,param,param,hw.1]
      rw [m,f,hw.2]
      exact ⟨rfl,rfl⟩
  · have cont : ContinuousOn (q.disk j) (Metric.ball (0:ℂ) 1) :=
      (Frame.cont_word (f:=q.mirrors) q.lift centered charts (Flag.head j)).comp_continuousOn
        (charts q.center).cont
    refine ⟨b,none,P,fun _ => 0,⟨rfl,rfl⟩,?_⟩
    filter_upwards [Window.outside _ cont centered charts h] with w hw
    exact ⟨hw,by simp only [term,point,hw,zero_mul]⟩

#print axioms fit
end
end Bolza.Quasi.Surface.Layout
