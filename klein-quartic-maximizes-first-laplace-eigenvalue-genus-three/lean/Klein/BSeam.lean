import BCellCollar

namespace Klein.Primitive.Lifted.Darts
open Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option maxRecDepth 36000

/-! Read the two sides of a contour from a cylindrical chart.
Use an unbounded coordinate across the collar and allow periodicity
along its length. Two sample points specify the side of the base. -/
variable {X : Type} [TopologicalSpace X] {n : ℕ} {x : X}

def rims (r : Fin n → ℝ × ℝ → X) (i : Fin n) := range fun t => r i (t,0)
def basin (x : X) (r : Fin n → ℝ × ℝ → X) := connectedComponentIn (⋃ i, rims r i)ᶜ x

structure Seams (x : X) (n : ℕ) where
  chart : Fin n → ℝ × ℝ → X
  cont : ∀ i, Continuous (chart i)
  opened : ∀ i, IsOpenMap (chart i)
  closed : ∀ i, IsClosed (rims chart i)
  separate : ∀ i j, i ≠ j → Disjoint (rims chart i) (rims chart j)
  off : ∀ i p, p.2 ≠ 0 → chart i p ∉ ⋃ j, rims chart j
  away : x ∉ ⋃ i, rims chart i
  plus : ∀ i, chart i (0,1) ∈ basin x chart
  minus : ∀ i, chart i (0,-1) ∉ basin x chart

namespace Seams
variable (s : Seams x n)
def middle := basin x s.chart
def region := closure s.middle
def holes := ⋃ i, rims s.chart i

theorem shut : IsClosed s.holes := isClosed_iUnion_of_finite s.closed

theorem contains : x ∈ s.middle := mem_connectedComponentIn s.away

theorem interior_sample (i : Fin n) {p : ℝ × ℝ} (h : 0 < p.2) : s.chart i p ∈ s.middle := by
  let U := (univ : Set ℝ) ×ˢ (Ioi (0:ℝ))
  have c : IsPreconnected U := isPreconnected_univ.prod isPreconnected_Ioi
  have a : s.chart i '' U ⊆ s.holesᶜ := by
    rintro _ ⟨q,hq,rfl⟩
    exact s.off _ _ (ne_of_gt hq.2)
  have l := (c.image _ (s.cont i).continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ (show ((0,1) : ℝ × ℝ) ∈ U from by simp [U])) a
  unfold middle basin
  rw [connectedComponentIn_eq (s.plus i)]
  exact l (mem_image_of_mem _ ⟨trivial,h⟩)

theorem exterior_sample (i : Fin n) {p : ℝ × ℝ} (h : p.2 < 0) : s.chart i p ∉ s.middle := by
  intro u
  let U := (univ : Set ℝ) ×ˢ (Iio (0:ℝ))
  have c : IsPreconnected U := isPreconnected_univ.prod isPreconnected_Iio
  have a : s.chart i '' U ⊆ s.holesᶜ := by
    rintro _ ⟨q,hq,rfl⟩
    exact s.off _ _ (ne_of_lt hq.2)
  apply s.minus i
  unfold middle basin at u
  rw [basin,connectedComponentIn_eq u]
  exact (c.image _ (s.cont i).continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ (show p ∈ U from ⟨trivial,h⟩)) a
    (mem_image_of_mem _ (show ((0,-1) : ℝ × ℝ) ∈ U from by simp [U]))
end Seams
end
end Klein.Primitive.Lifted.Darts
