import MWWindows
namespace Klein.Spline.Deck.Patches
open MeasureTheory Real Torus Axis Set Finset
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 32000

namespace Window

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {ell a b c : ℝ}
    (u : Projection μ ell) (he : 3.92932 < ell)

def sum1 (ha : a/2 ∈ box) (f : Field) (x : X) :=
  ∑ p ∈ (tube he ha).points u x, eval f p.1
def sum2 (w : Crossing a b c) (h : Face.supp a b c) (f g : Field) (x : X) :=
  ∑ p ∈ (squareGrid w he h).points u x, eval f p.1 * eval g p.2

variable [IsFiniteMeasure μ]

theorem integral1 (ha : a/2 ∈ box) (f : Field) (hf : regular f) :
    Integrable (sum1 u he ha f) μ ∧ (∫ x, sum1 u he ha f x ∂μ) = one f*a := by
  let T := tube he ha
  have eq (x : X) : sum1 u he ha f x =
      ∑ i ∈ range 15, T.piece u i (fun p => f i p.1) x := by
    symm
    exact slice_sum (range 15) (T.points u x) T.tag
      (fun p hp => (T.valid p ((T.mem u).mp hp).1).1) (fun i p => f i (T.pt p).1)
  rw [one,Finset.sum_mul]
  refine assemble _ _ _ _ eq ?_
  intro i hi
  have z := price_sum u (T.patch i hi) ((hf i hi).comp continuous_fst)
    (T.price_sum_eq u i hi (fun p => f i p.1))
  refine ⟨z.1,z.2.trans ?_⟩
  simp only [T,tube,Function.comp_def,Fermi.rectangle _ _ _ _ _ _ (hf i hi),
    Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul]
  norm_num
  ring

theorem integral2 (w : Crossing a b c) (h : Face.supp a b c)
    (f g : Field) (hf : regular f) (hg : regular g) :
    Integrable (sum2 u he w h f g) μ ∧
    (∫ x, sum2 u he w h f g x ∂μ) = plane f g (angle a b c) := by
  let T := squareGrid w he h
  have eq (x : X) : sum2 u he w h f g x =
      ∑ k ∈ range 15 ×ˢ range 15, T.piece u k (tensor f g k) x := by
    symm
    exact slice_sum (range 15 ×ˢ range 15) (T.points u x) T.tag
      (fun p hp => (T.valid p ((T.mem u).mp hp).1).1) (fun k p => tensor f g k (T.pt p))
  have y := assemble _ _ (fun k => planeCell f g k.1 k.2 false (angle a b c) +
      planeCell f g k.1 k.2 true (angle a b c)) _ eq (μ:=μ) (by
    rintro ⟨i,j⟩ hij
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    have ch : Continuous (tensor f g (i,j)) :=
      ((hf i hi).comp continuous_fst).mul ((hg j hj).comp continuous_snd)
    have z := price_sum u (T.patch _ hij) ch (T.price_sum_eq u _ hij _)
    refine ⟨z.1,z.2.trans ?_⟩
    have onePiece (r s : Bool) :
        (∫ x, (T.patch _ hij (r,s)).push u (tensor f g (i,j)) x ∂μ) =
          quadrant w (i,j) (tensor f g (i,j)) r s := by
      rw [Patch.integrate _ _ ch]
      simp only [T,squareGrid,Face.jacobian]
      rfl
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,onePiece,
      sector _ _ _ _ _ _ _ (show 0 < b by linarith only [h.2.1.1])
        (show 0 < c by linarith only [h.2.2.1])]
    norm_num
    ring)
  exact ⟨y.1,y.2.trans (Finset.sum_product _ _ _)⟩

#print axioms integral1
#print axioms integral2

end Window
end
end Klein.Spline.Deck.Patches
