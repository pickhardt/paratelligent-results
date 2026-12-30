import SeventeenHyperbolic
import SeventeenCayley
import SeventeenScale
import SeventeenLocal
import SeventeenJac
import SeventeenDescend

/-! # A cylinder in the universal plane

The half-plane coordinate has modulus exp(ℓs) and signed distance
Rt from the imaginary axis. Composing it with a centered Cayley
map gives a transition to a Poincaré disk. The same transition gives
both the metric at the center and the area on the full patch. -/
namespace Bolza.Tube
open Set Filter Topology Metric MeasureTheory
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

def diskMap (ℓ : ℝ) (a η : ℂ) := cayley a η ∘ upper ℓ

theorem disk_in {a η : ℂ} (ha : 0 < a.im) (he : ‖η‖ = 1) (ℓ : ℝ) (u : ℂ) :
    diskMap ℓ a η u ∈ ball (0:ℂ) 1 := cayley_ball ha he (upper_pos ℓ u)

theorem disk_smooth {a : ℂ} (ha : 0 < a.im) (η : ℂ) (ℓ : ℝ) (u : ℂ) :
    ContDiffAt ℝ 1 (diskMap ℓ a η) u :=
  (cayley_smooth ha (upper_pos ℓ u)).comp u (upper_smooth ℓ).contDiffAt

theorem disk_metric {a η : ℂ} (ha : 0 < a.im) (he : ‖η‖ = 1) (ℓ : ℝ) (u v : ℂ) :
    4 * ‖fderiv ℝ (diskMap ℓ a η) u v‖^2 =
      (1-‖diskMap ℓ a η u‖^2)^2 * ((ℓ * weight u.im)^2*v.re^2 + R^2*v.im^2) := by
  have hz := upper_pos ℓ u
  have h := cayley_metric ha he hz (fderiv ℝ (upper ℓ) u v)
  have c := (cayley_smooth (η := η) ha hz).differentiableAt le_rfl
  rw [diskMap, fderiv_comp u c ((upper_smooth ℓ).differentiable le_rfl u),
    ContinuousLinearMap.comp_apply, Function.comp_apply]
  apply mul_right_cancel₀ (pow_ne_zero 2 hz.ne')
  rw [h, upper_metric]
  ring

variable {X : Type}
def scaled (p : X → ℂ → X) (x : X) (z : ℂ) := p x (z / 2)

structure Plane (p : X → ℂ → X) (ℓ : ℝ) where
  pos : 0 < ℓ
  q : ℂ → X
  period : ∀ z, q (z + 1) = q z
  lift : ∀ w, ∃ η, ‖η‖ = 1 ∧
    ∀ u, p (q w) (diskMap ℓ (upper ℓ w) η u) = q u

namespace Plane
variable {p : X → ℂ → X} {ℓ : ℝ} (a : Plane p ℓ)

theorem periodic (z : ℂ) (n : ℤ) : a.q (z + (n:ℂ)) = a.q z := by
  have periodic : Function.Periodic a.q 1 := a.period
  simpa using periodic.zsmul n z

theorem transition (w : ℂ) :
    ∃ f : ℂ → ℂ, f 0 = 0 ∧ ContDiffAt ℝ 1 f 0 ∧
      (∃ K : ℝ, 0 < K ∧ ∀ v : ℂ, ‖fderiv ℝ f 0 v‖^2 = K^2 * v.re^2 + R^2 * v.im^2) ∧
      ∀ᶠ z in 𝓝 (0:ℂ), a.q (w+z) = scaled p (a.q w) (f z) := by
  obtain ⟨η,he,h⟩ := a.lift w
  let D := diskMap ℓ (upper ℓ w) η
  have hz : D w = 0 := cayley_self _ _
  obtain ⟨z,c,m⟩ := recenter_metric (disk_smooth (upper_pos ℓ w) η ℓ w)
    hz (disk_metric (upper_pos ℓ w) he ℓ w)
  refine ⟨_,z,c,⟨_, mul_pos a.pos (weight_pos _), m⟩,Eventually.of_forall ?_⟩
  intro t
  rw [scaled, recenter, mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)]
  exact (h _).symm

variable [TopologicalSpace X]

def OpenDisks (p : X → ℂ → X) : Prop :=
  ∀ x, ∃ e : PartialHomeomorph ℂ X, 0 ∈ e.source ∧ ⇑e = p x

theorem projection (h : OpenDisks p) : IsLocalHomeomorph a.q :=
  local_criterion (chart := scaled p) (fun x => half_chart (h x)) a.transition

variable [MeasurableSpace X] {ν : Measure X}

theorem area_law (chart : ∀ x, Bolza.Disk.Chart ν (p x)) :
    ∀ w : ℂ, ∃ U ∈ 𝓝 w, ∀ A : Set ℂ, MeasurableSet A → A ⊆ U →
      InjOn a.q A → ν (a.q '' A) = planeArea ℓ A := by
  intro w
  obtain ⟨η,he,h⟩ := a.lift w
  refine ⟨univ,univ_mem,?_⟩
  intro A hA _ i
  rw [planeArea, withDensity_apply _ hA]
  exact local_area a.pos (chart (a.q w)) hA i (diskMap ℓ (upper ℓ w) η)
    (fun u _ => (disk_smooth (upper_pos ℓ w) η ℓ u).differentiableAt le_rfl)
    (fun u _ => ⟨disk_in (upper_pos ℓ w) he ℓ u,h u⟩)
    (fun u _ => disk_metric (upper_pos ℓ w) he ℓ u)

#print axioms projection
#print axioms area_law
end Plane
end
end Bolza.Tube
