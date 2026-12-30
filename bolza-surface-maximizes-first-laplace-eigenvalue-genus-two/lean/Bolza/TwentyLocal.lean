import TwentyLift
import TwentyShift

/-! # Local actions in centered coordinates -/
namespace Bolza.Quasi.Mirrors
open Filter Metric MeasureTheory Topology
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 9500
variable {X : Type} {p : X → ℂ → X} {g h : X → X}

def LocalAction (p : X → ℂ → X) (g : X → X) : Prop :=
  ∀ y, ∃ A : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ w : ℂ, ‖w‖ < 1 → g (p y w) = p (g y) (A w)

namespace LocalAction

theorem comp (a : LocalAction p g) (b : LocalAction p h) : LocalAction p (g ∘ h) := by
  intro y
  obtain ⟨A,a'⟩ := a (h y)
  obtain ⟨B,b'⟩ := b y
  refine ⟨B.trans A,?_⟩
  intro w hw
  rw [Function.comp_apply,b' w hw]
  exact a' (B w) (by rwa [B.norm_map])

theorem inverse (a : LocalAction p g) (l : Function.LeftInverse h g)
    (r : Function.RightInverse h g) : LocalAction p h := by
  intro y
  obtain ⟨A,a'⟩ := a (h y)
  refine ⟨A.symm,?_⟩
  intro w hw
  have u := a' (A.symm w) (by rwa [A.symm.norm_map])
  rw [r y,A.apply_symm_apply] at u
  rw [← u,l]

theorem scaled (a : LocalAction p g) (y : X) :
    ∃ A : ℂ ≃ₗᵢ[ℝ] ℂ, (fun z => g (Tube.scaled p y z)) =ᶠ[𝓝 0]
      fun z => Tube.scaled p (g y) (A z) := by
  obtain ⟨A,e⟩ := a y
  refine ⟨A,?_⟩
  filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 2)] with z hz
  rw [mem_ball,dist_zero_right] at hz
  have small : ‖z/2‖ < 1 := by
    rw [norm_div,Complex.norm_ofNat]
    linarith
  have half (v : ℂ) : v/2 = (1/2:ℝ) • v := by
    rw [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
  rw [Tube.scaled,e _ small,Tube.scaled,half,map_smul,← half]

variable [TopologicalSpace X] [MeasurableSpace X] {ν : Measure X}

theorem continuous (a : LocalAction p g) (centered : Tube.Centered p)
    (charts : ∀ x, Disk.Chart ν (p x)) : Continuous g := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨A,e⟩ := a x
  have inU : (0:ℂ) ∈ Tube.unitDisk := mem_ball_self one_pos
  have c : ContinuousAt (p (g x) ∘ A) 0 :=
    ((charts (g x)).cont.continuousAt
      (isOpen_ball.mem_nhds (show A 0 ∈ Tube.unitDisk by rwa [map_zero]))).comp A.continuous.continuousAt
  intro V hV
  have n : (p (g x) ∘ A) ⁻¹' V ∈ 𝓝 (0:ℂ) := by
    apply c
    rwa [Function.comp_apply,map_zero,centered.center]
  have k := centered.move.open_at centered.op centered.center x 0 inU _
    (inter_mem (isOpen_ball.mem_nhds inU) n)
  rw [centered.center] at k
  apply mem_of_superset k
  rintro _ ⟨z,⟨hz,hz'⟩,rfl⟩
  change g (p x z) ∈ V
  rw [e z (by simpa only [Tube.unitDisk,mem_ball,dist_zero_right] using hz)]
  exact hz'

theorem measurable [BorelSpace X] (a : LocalAction p g) (centered : Tube.Centered p)
    (charts : ∀ x, Disk.Chart ν (p x)) : Measurable g :=
  (a.continuous centered charts).measurable

#print axioms continuous
#print axioms measurable
#print axioms scaled
end LocalAction

theorem Lifts.localAction [TopologicalSpace X] {x : X} {F R C : X → X}
    (a : Lifts (p x) F R C) (centered : Tube.Centered p) :
    LocalAction p F ∧ LocalAction p R ∧ LocalAction p C :=
  ⟨transport centered star (fun _ => star_inside) a.flip compatible_star,
   transport centered spin (fun _ => spin_inside) a.rot compatible_spin,
   transport centered circle (fun _ => circle_inside) a.cross compatible_circle⟩

#print axioms Lifts.localAction
end
end Bolza.Quasi.Mirrors
