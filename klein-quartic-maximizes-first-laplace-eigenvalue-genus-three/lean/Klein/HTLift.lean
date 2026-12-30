import HTCross
import HHNormal

/-! # Pushdown on the three cyclic covers

The diagonal uses the same sheet twice. The retained off-diagonal
terms use ordered pairs of different sheets at crossings. Positivity
lets us discard all other pairs before integrating. -/
namespace Klein.Spline
open MeasureTheory Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 25000

abbrev Field := ℕ → ℝ → ℝ
def regular (f : Field) := ∀ i ∈ range 15, Continuous (f i)
def product (f g : Field) : Field := fun i t => f i t * g i t

structure Sheets (X : Type) where
  active : X → Finset ℕ
  edges : X → Finset (ℕ × ℕ)
  index : X → ℕ → ℕ
  arg : X → ℕ → ℝ
  cell : ∀ x, ∀ i ∈ active x, index x i ∈ range 15 ∧ arg x i ∈ Set.Icc (0:ℝ) 1
  distinct : ∀ x, ∀ p ∈ edges x, p.1 ∈ active x ∧ p.2 ∈ active x ∧ p.1 ≠ p.2

namespace Sheets
variable {X : Type} (s : Sheets X)
def atSheet (f : Field) (x : X) (i : ℕ) := f (s.index x i) (s.arg x i)
def push (f : Field) (x : X) := ∑ i ∈ s.active x, s.atSheet f x i
def off (f g : Field) (x : X) := ∑ p ∈ s.edges x, s.atSheet f x p.1 * s.atSheet g x p.2

theorem discard (x : X) : s.push (product profile response) x + s.off profile response x ≤
    s.push profile x * s.push response x := by
  let t := s.active x
  let d : ℕ ↪ ℕ × ℕ := ⟨fun i => (i,i),fun _ _ h => congrArg Prod.fst h⟩
  let z := fun p : ℕ × ℕ => s.atSheet profile x p.1 * s.atSheet response x p.2
  have dis : Disjoint (t.map d) (s.edges x) := by
    rw [Finset.disjoint_left]
    intro p hp h
    obtain ⟨i,_,rfl⟩ := mem_map.mp hp
    exact (s.distinct _ _ h).2.2 rfl
  have sub : t.map d ∪ s.edges x ⊆ t ×ˢ t := by
    intro p hp
    rcases mem_union.mp hp with q|q
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp q
      exact mem_product.mpr ⟨hi,hi⟩
    · exact mem_product.mpr ⟨(s.distinct _ _ q).1,(s.distinct _ _ q).2.1⟩
  have cmp : (∑ p ∈ t.map d ∪ s.edges x, z p) ≤ ∑ p ∈ t ×ˢ t, z p := by
    apply sum_le_sum_of_subset_of_nonneg sub
    intro p hp _
    have a := s.cell x _ (mem_product.mp hp).1
    have b := s.cell x _ (mem_product.mp hp).2
    exact mul_nonneg (div_nonneg (positive (shape a.1).1 a.2) (by norm_num))
      (div_nonneg (positive (shape b.1).2.1 b.2) (by norm_num))
  rw [sum_union dis,sum_map,Finset.sum_product] at cmp
  unfold push off
  rw [sum_mul]
  simp only [Finset.mul_sum]
  exact cmp
end Sheets

def one (f : Field) := ∑ i ∈ range 15, 2*(∫ t, f i t ∂unitMeasure)/6

def planeCell (f g : Field) (i j : ℕ) (b : Bool) (c : ℝ) :=
  (∫ p, f i p.1*g j p.2 * (2/√(rad i j (sign b) c p)) ∂square) / 36

def plane (f g : Field) (c : ℝ) := ∑ i ∈ range 15, ∑ j ∈ range 15,
  (planeCell f g i j false c + planeCell f g i j true c)

theorem plane_eq : plane profile response = J := by
  have h (i j : ℕ) (b : Bool) (c : ℝ) : planeCell profile response i j b c = tile i j b c := by
    have eq (p : ℝ × ℝ) : profile i p.1*response j p.2 * (2/√(rad i j (sign b) c p)) =
        (weight (F i) (K j) p * (2/√(rad i j (sign b) c p))) / (10^14*26779329066) := by
      unfold profile response weight; ring
    unfold planeCell tile
    simp_rw [eq]
    rw [integral_div]; ring
  funext c
  unfold plane J
  simp_rw [h]
#print axioms Sheets.discard
end
end Klein.Spline
