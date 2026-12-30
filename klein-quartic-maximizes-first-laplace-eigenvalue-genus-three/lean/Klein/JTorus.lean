import JMeasure
import JGreen

/-! # Tube estimate from the two local volume formulas

The cyclic charts are indexed by a cuff and a panel. The plane
charts use ordered lifts, two panel numbers, and the signs of the
two signed distances. The input is the ordinary chart integral
for an arbitrary continuous function on one rectangle. -/
namespace Klein.Spline
open MeasureTheory Real Finset Torus
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option maxRecDepth 35000

namespace Deck
variable {X : Type} {lam a b c : ℝ} {W : Primitive.Weak lam X}

def sizes (a b c : ℝ) (i : Fin 3) := if i=0 then a else if i=1 then b else c
def angles (a b c : ℝ) (i : Fin 3) := angle (sizes a b c i/2)
    (sizes a b c (start i)/2) (sizes a b c (stop i)/2)

structure TorusData (A : Area W) (a b c : ℝ) where
  d : X → Lifts
  pos : ∀ i, 0 < sizes a b c i
  axes : ∀ i, Axis.Crossing (sizes a b c i/2) (sizes a b c (start i)/2)
    (sizes a b c (stop i)/2)
  cyclic : ∀ k : Fin 3 × ℕ, k.2 ∈ range 15 → ∀ h, Continuous h →
    Integrable (strip d k h) A.μ ∧ (∫ x, strip d k h x ∂A.μ) =
      (2*(∫ s, h s ∂unitMeasure)/6)*sizes a b c k.1
  planar : ∀ t, ∀ k ∈ range 15 ×ˢ range 15, ∀ h, Continuous h →
    Integrable (block d t k h) A.μ ∧ (∫ x, block d t k h x ∂A.μ) =
      ∑ r : Bool, ∑ s : Bool, quadrant (axes t.1) k h r s
  boundary : Dirichlet A (sheets d)

namespace TorusData
variable {A : Area W} (z : TorusData A a b c)
include z
theorem single (f : Field) (hf : regular f) :
    Integrable ((sheets z.d).push f) A.μ ∧
    (∫ x, (sheets z.d).push f x ∂A.μ) = one f*(a+b+c) := by
  letI := A.measurable
  have v := assemble ((univ : Finset (Fin 3)) ×ˢ range 15)
    (fun k => strip z.d k (f k.2))
    (fun k => 2*(∫ s, f k.2 s ∂unitMeasure)/6*sizes a b c k.1)
    ((sheets z.d).push f) (disintegrate z.d f) (μ:=A.μ) (by
      intro k hk
      have q := (mem_product.mp hk).2
      exact z.cyclic k q _ (hf _ q))
  refine ⟨v.1,v.2.trans ?_⟩
  rw [Finset.sum_product,Fin.sum_univ_three]
  simp [sizes,one,←sum_mul]
  ring

theorem double (t : Tag) (f g : Field) (hf : regular f) (hg : regular g) :
    Integrable (fun x => (z.d x).orbit f g t) A.μ ∧
    (∫ x, (z.d x).orbit f g t ∂A.μ) = plane f g (angles a b c t.1) := by
  letI := A.measurable
  have v := assemble (range 15 ×ˢ range 15) (fun k => block z.d t k (tensor f g k))
    (fun k => planeCell f g k.1 k.2 false (angles a b c t.1) +
      planeCell f g k.1 k.2 true (angles a b c t.1))
    (fun x => (z.d x).orbit f g t) (decompose z.d t f g) (μ:=A.μ) (by
      rintro ⟨i,j⟩ h
      obtain ⟨hi,hj⟩ := mem_product.mp h
      have e := z.planar t (i,j) h (tensor f g (i,j))
        (((hf _ hi).comp continuous_fst).mul ((hg _ hj).comp continuous_snd))
      refine ⟨e.1,e.2.trans ?_⟩
      simp only [Fintype.sum_bool,sector _ _ _ _ _ _ _ (half_pos (z.pos _)) (half_pos (z.pos _)),angles]
      norm_num
      ring)
  exact ⟨v.1,v.2.trans (Finset.sum_product _ _ _)⟩

theorem pairs (f g : Field) (hf : regular f) (hg : regular g) :
    Integrable ((sheets z.d).off f g) A.μ ∧
    (∫ x, (sheets z.d).off f g x ∂A.μ) = 2*pair (plane f g) (a/2) (b/2) (c/2) := by
  letI := A.measurable
  have v := assemble univ (fun t x => (z.d x).orbit f g t)
    (fun t : Tag => plane f g (angles a b c t.1))
    ((sheets z.d).off f g) (partition z.d f g) (μ:=A.μ) (fun t _ => z.double t f g hf hg)
  refine ⟨v.1,v.2.trans ?_⟩
  rw [Fintype.sum_prod_type,Fin.sum_univ_three]
  simp [Fintype.sum_bool,angles,sizes,start,stop,pair]
  ring

def cover : Cover A a b c where
  s := sheets z.d
  unfoldOne := z.single
  unfoldTwo := z.pairs
  green := z.boundary.green

#print axioms cover
end TorusData

end Deck
end
end Klein.Spline
