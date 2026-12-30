import QDSection

/-! Compactness of the disjoint union of chambers gives a uniform
bound on a homogeneous section in terms of its largest coordinate. -/
namespace Klein.Stability.Tiles.Triangulation
open Symmetry.Canonical Filter Topology Jets
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 29000
open MeasureTheory ComplexTest
namespace CyclicCover

def size (p : Triple) := max ‖p 0‖ (max ‖p 1‖ ‖p 2‖)
def Bounded (H : Triple → ℂ) (C : ℝ) := 0 ≤ C ∧
  ∀ p, Cone p → ‖H p‖ ≤ C * size p ^ 2

theorem pos {p : Triple} (h : Cone p) : 0 < size p := by
  by_contra! e
  simp [size] at e
  exact h.1 (by funext i;fin_cases i;exact e.1;exact e.2.1;exact e.2.2)

theorem estimate {S : Type} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
    {μ : Measure S} {d : Trivialization μ}
    (b : Disks d) (m : Meets b) (q : harmonicSpace d) : ∃ C, Bounded (b.descend q) C := by
  let f := fun x => ‖q.val x‖ / size (b.forms.v x)^2
  have cf : Continuous f := by
    have cm : Continuous (fun x => size (b.forms.v x)) :=
      (b.forms.continuous 0).norm.max ((b.forms.continuous 1).norm.max (b.forms.continuous 2).norm)
    exact q.property.1.norm.div (cm.pow 2) (fun x => pow_ne_zero _ (pos (b.vertex x)).ne')
  obtain ⟨x,_,_,_⟩ := b.covers ![1,0,0] (by intro e;simpa using congrFun e 0) (by simp [klein])
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMaxOn ⟨x,Set.mem_univ _⟩ cf.continuousOn
  refine ⟨f a,by unfold f;positivity,?_⟩
  intro p hp
  obtain ⟨⟨z,c⟩,hc,e⟩ := b.lifts p hp
  change p = c • b.forms.v z at e
  have v : ‖q.val z‖ ≤ f a * size (b.forms.v z)^2 :=
    (div_le_iff₀ (pow_pos (pos (b.vertex z)) 2)).mp (ha (Set.mem_univ z))
  have nr : ‖readField q z‖ = ‖q.val z‖ := by
    cases h : d.orientation z <;> simp [readField,bel,direct_value,h]
  have eq : size (c • b.forms.v z) = ‖c‖ * size (b.forms.v z) := by
    simp [size,norm_mul,mul_max_of_nonneg _ _ (norm_nonneg c)]
  rw [e,b.value m q _ _ hc,norm_mul,norm_pow,nr,eq,mul_pow,mul_left_comm (f a)]
  exact mul_le_mul_of_nonneg_left v (sq_nonneg _)
end CyclicCover
end
end Klein.Stability.Tiles.Triangulation
