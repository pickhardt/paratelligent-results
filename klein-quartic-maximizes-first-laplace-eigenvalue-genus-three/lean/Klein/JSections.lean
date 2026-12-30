import JDeck

/-! # Disintegration by panel and by ordered crossing

The sheet and translate sets need not have constant cardinality.
The sums here are finite pointwise, before any integration. -/
namespace Klein.Spline
open MeasureTheory Real Finset Torus
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option maxRecDepth 35000

namespace Deck
variable {X : Type} {lam a b c : ℝ} {W : Primitive.Weak lam X}

theorem slice_sum {ι κ : Type} [DecidableEq κ] (q : Finset κ) (t : Finset ι)
    (tag : ι → κ) (active : ∀ n ∈ t, tag n ∈ q) (F : κ → ι → ℝ) :
    ∑ k ∈ q, ∑ n ∈ t, (if tag n = k then F k n else 0) = ∑ n ∈ t, F (tag n) n := by
  rw [sum_comm]
  exact sum_congr rfl fun n hn => by simp [active n hn]

def strip (d : X → Lifts) (k : Fin 3 × ℕ) (h : ℝ → ℝ) (x : X) :=
  ∑ n ∈ (d x).active, if ((d x).color n,(d x).index n) = k then h ((d x).arg n) else 0

def cell (r : Lifts) (t : Tag) (n : ℕ) :=
  (r.index (r.first t n), r.index (r.second t n))

def block (d : X → Lifts) (t : Tag) (k : ℕ × ℕ) (h : ℝ × ℝ → ℝ) (x : X) :=
  ∑ n ∈ (d x).retain t, if cell (d x) t n = k then
    h ((d x).arg ((d x).first t n),(d x).arg ((d x).second t n)) else 0

def tensor (f g : Field) (k : ℕ × ℕ) (p : ℝ × ℝ) := f k.1 p.1 * g k.2 p.2

theorem disintegrate (d : X → Lifts) (f : Field) (x : X) :
    (sheets d).push f x = ∑ k ∈ (univ : Finset (Fin 3)) ×ˢ range 15, strip d k (f k.2) x := by
  apply Eq.symm
  exact slice_sum _ (d x).active (fun n => ((d x).color n,(d x).index n))
    (fun n hn => mem_product.mpr ⟨mem_univ _,((d x).cell n hn).1⟩)
    (fun (k : Fin 3 × ℕ) n => f k.2 ((d x).arg n))

theorem decompose (d : X → Lifts) (t : Tag) (f g : Field) (x : X) :
    (d x).orbit f g t = ∑ k ∈ range 15 ×ˢ range 15, block d t k (tensor f g k) x := by
  apply Eq.symm
  refine slice_sum _ ((d x).retain t) (cell (d x) t) ?_
    (fun k n => tensor f g k ((d x).arg ((d x).first t n),(d x).arg ((d x).second t n)))
  intro n hn
  have s := (d x).sheets t n hn
  exact mem_product.mpr ⟨((d x).cell _ s.1).1,((d x).cell _ s.2).1⟩

theorem assemble {ι : Type} [MeasurableSpace X] {μ : Measure X}
    (q : Finset ι) (f : ι → X → ℝ) (g : ι → ℝ) (F : X → ℝ)
    (eq : ∀ x, F x = ∑ i ∈ q, f i x)
    (piece : ∀ i ∈ q, Integrable (f i) μ ∧ (∫ x, f i x ∂μ) = g i) :
    Integrable F μ ∧ (∫ x, F x ∂μ) = ∑ i ∈ q, g i := by
  have h := fun i hi => (piece i hi).1
  rw [funext eq]
  refine ⟨integrable_finset_sum _ h,?_⟩
  rw [integral_finset_sum _ h]
  exact sum_congr rfl (fun i hi => (piece i hi).2)
#print axioms assemble

end Deck
end
end Klein.Spline
