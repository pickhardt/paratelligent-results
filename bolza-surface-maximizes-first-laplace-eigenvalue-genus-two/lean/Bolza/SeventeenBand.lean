import SeventeenCircle
import SeventeenArea
import SeventeenMeasure
import SeventeenStripDefs
import SeventeenParam
import SeventeenBranches
import SeventeenEven
import SixteenSystole

/-! # The actual fibers of the immersed signed band

The axis is ℝ/ℤ. A fiber contains one point per lift modulo the
core translation. Only its intersection with the closed band is
used. In particular the axis has no artificial second copy. -/
namespace Bolza.Tube
open Set MeasureTheory Real Filter Topology
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000

def Poincare {X : Type} [MeasurableSpace X] (ν : Measure X) (d : ℝ)
    (chart : X → ℂ → X) : Prop := ∀ F G, COne chart F G →
      d * ((∫ y, (F y)^2 ∂ν) - (∫ y, F y ∂ν)^2) ≤ ∫ y, ‖G y‖^2 ∂ν

abbrev Cyl := Axis × ℝ
abbrev σ : Measure Axis := axisMeasure axis
theorem prob : IsProbabilityMeasure σ := axis_prob axis_local.continuous

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]

structure Immersion (ν : Measure X) (ℓ : ℝ) (chart : X → ℂ → X) where
  pos : 0 < ℓ
  p : Cyl → X
  coord : Parametrization p chart
  area : ∀ A, MeasurableSet A → A ⊆ band Axis → InjOn p A →
    ν (p '' A) = fermiArea σ ℓ A

namespace Immersion
variable {ν : Measure X} {ℓ ξ : ℝ} {chart : X → ℂ → X}
    (c : Immersion ν ℓ chart) (e : Eigenmode ξ)

def fiber : X → Finset Cyl := (fiber_list (band_compact Axis) c.coord.proj).choose

theorem mem (x : X) (y : Cyl) : y ∈ c.fiber x ↔ y ∈ band Axis ∧ c.p y = x :=
  (fiber_list (band_compact Axis) c.coord.proj).choose_spec x y

def F (x : X) := ∑ y ∈ c.fiber x, e.profile y.2
def G (x : X) := ∑ y ∈ c.fiber x, (deriv e.profile y.2 / R) • c.coord.normal y
def total (g : Cyl → ℝ) (x : X) := ∑ y ∈ c.fiber x, g y

def source (y : Cyl) := deriv e.profile y.2 / R * ⟪c.coord.normal y, c.G e (c.p y)⟫_ℝ
def target (y : Cyl) := (e.profile y.2 - e.a) * c.F e (c.p y)

theorem square : c.total (fun y => e.profile y.2 * c.F e (c.p y)) =
    fun x => (c.F e x)^2 := by
  funext x
  unfold total
  rw [sq]
  conv_rhs => lhs; unfold F
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun y hy => by dsimp only; rw [((c.mem x y).mp hy).2]

theorem work : c.total (c.source e) = fun x => ‖c.G e x‖^2 := by
  funext x
  rw [← real_inner_self_eq_norm_sq]
  conv_rhs => lhs; unfold G
  rw [sum_inner]
  exact Finset.sum_congr rfl fun y hy => by
    rw [source, ((c.mem x y).mp hy).2, real_inner_smul_left]

theorem target_le (x : X) :
    c.total (c.target e) x ≤ (c.F e x)^2 - e.a * c.F e x := by
  have h : c.total (c.target e) x =
      (c.F e x - (c.fiber x).card * e.a) * c.F e x := by
    have z : (c.fiber x).card * e.a = ∑ _y ∈ c.fiber x, e.a := by simp
    rw [z]
    conv_rhs => lhs; lhs; unfold F
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun y hy => by rw [target, ((c.mem x y).mp hy).2]
  rw [h,sq,← sub_mul]
  by_cases empty : c.fiber x = ∅
  · simp [F,empty]
  have h₁ : (1:ℝ) ≤ (c.fiber x).card := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_left (le_mul_of_one_le_left e.a_pos.le h₁) _)
    (Finset.sum_nonneg fun _ _ => e.profile_nonneg _)

variable [T2Space X] [BorelSpace X]

theorem unfold_integral (g : Cyl → ℝ) (hg : Continuous g) :
    Integrable (c.total g) ν ∧ (∫ x, c.total g x ∂ν) =
      ℓ * R / (4*π) * ∫ θ, (∫ t in (-1:ℝ)..1, g (θ,t) * weight t) ∂σ := by
  letI := prob
  have hi : ∀ y, ∃ u ∈ 𝓝 y, InjOn c.p u := by
    intro y
    obtain ⟨u,ho,hy,hu⟩ := c.coord.proj.isLocallyInjective y
    exact ⟨u,ho.mem_nhds hy,hu⟩
  obtain ⟨i,h⟩ := area_fibers (band_compact Axis) c.coord.proj.continuous hi c.area
    c.fiber c.mem g hg.continuousOn (area_ne_top σ ℓ c.pos)
  exact ⟨i, h.trans (fermi_integral σ ℓ c.pos g hg.continuousOn)⟩

theorem mass : Integrable (c.F e) ν ∧ (∫ x, c.F e x ∂ν) = ℓ * e.a * sinh R / (2*π) := by
  letI := prob
  have h := c.unfold_integral (fun y => e.profile y.2)
    (e.profile_C1.continuous.comp continuous_snd)
  refine ⟨h.1,h.2.trans ?_⟩
  simp only [integral_const, measureReal_univ_eq_one,one_smul]
  rw [show ℓ * R / (4*π) * (∫ t in (-1:ℝ)..1, e.profile t * weight t) =
    ℓ / (4*π) * (R * ∫ t in (-1:ℝ)..1, e.profile t * weight t) by ring, e.signed_mean]
  ring

end Immersion
end
end Bolza.Tube
