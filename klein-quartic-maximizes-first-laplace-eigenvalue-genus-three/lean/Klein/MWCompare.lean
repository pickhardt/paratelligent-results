import MWPair
/-! Keep only the diagonal and the pairs induced by an actual crossing. -/
namespace Klein.Spline.Deck.Patches
open MeasureTheory Real Torus Axis Set Finset
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 32000

namespace Window

open Primitive.Lifted
variable {l : ℕ → ℝ} {ell a b c : ℝ} {C : Family l}

variable [MeasurableSpace C.Point] {μ : Measure C.Point} (B : Geometry C μ)
variable {i j k : ℕ} {x : C.Point}


theorem keep (hi : l i/2 ∈ box) (hj : l j/2 ∈ box) (x : C.Point)
    (t : Finset Plane) (f : Plane → Plane × Plane) (inj : Function.Injective f)
    (lands : ∀ p ∈ t, f p ∈ B.A i hi x ×ˢ B.A j hj x) :
    (∑ p ∈ t, eval profile (f p).1.1 * eval response (f p).2.1) ≤
      B.single i hi profile x * B.single j hj response x := by
  let z := fun p : Plane × Plane => eval profile p.1.1 * eval response p.2.1
  have sub : t.map ⟨f,inj⟩ ⊆ B.A i hi x ×ˢ B.A j hj x := by
    intro p hp
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hp
    exact lands _ hy
  have e : ∑ p ∈ t.map ⟨f,inj⟩, z p ≤ ∑ p ∈ B.A i hi x ×ˢ B.A j hj x, z p := by
    apply sum_le_sum_of_subset_of_nonneg sub
    intro p hp _
    obtain ⟨a,b⟩ := Finset.mem_product.mp hp
    obtain ⟨l₁,r₁,_⟩ := cell ((B.member hi).mp a).1
    obtain ⟨l₂,r₂,_⟩ := cell ((B.member hj).mp b).1
    exact mul_nonneg (div_nonneg (positive (shape l₁).1 r₁) (by norm_num))
      (div_nonneg (positive (shape l₂).2.1 r₂) (by norm_num))
  rw [Finset.sum_map,Finset.sum_product] at e
  unfold Geometry.single
  rw [sum_mul]
  simp only [Finset.mul_sum]
  exact e

theorem diagonal (hi : l i/2 ∈ box) (x : C.Point) :
    B.single i hi (product profile response) x ≤
      B.single i hi profile x * B.single i hi response x :=
  keep B hi hi x (B.A i hi x) (fun p => (p,p)) (fun _ _ h => congrArg Prod.fst h)
    (fun _ h => Finset.mem_product.mpr ⟨h,h⟩)

theorem regP : regular profile := by intro i _;unfold profile Quad.ev;fun_prop
theorem regR : regular response := by intro i _;unfold response Quad.ev;fun_prop
variable [IsFiniteMeasure μ]
theorem single_int (h : l i/2 ∈ box) (f : Field) (hf : regular f) :
    Integrable (B.single i h f) μ ∧ (∫ x, B.single i h f x ∂μ) = one f*l i :=
  integral1 (B.proj (chart C i 0)) (B.sys 0) h f hf

theorem self_bound (h : l i/2 ∈ box)
    (ok : Integrable (fun x => B.single i h profile x * B.single i h response x) μ) :
    diagTerm*l i ≤ ∫ x, B.single i h profile x * B.single i h response x ∂μ := by
  have v := single_int B h (product profile response) (fun n hn => (regP n hn).mul (regR n hn))
  exact v.2.ge.trans (integral_mono v.1 ok (diagonal B h))

namespace Hit
variable (w : Hit C i j k) (ne : i ≠ j) (z : support l i j k)

include ne w in
theorem off_bound
    (ok : Integrable (fun x => B.single i z.2.1 profile x * B.single j z.2.2 response x) μ) :
    J (angle (l k/2) (l i/2) (l j/2)) ≤
      ∫ x, B.single i z.2.1 profile x * B.single j z.2.2 response x ∂μ := by
  have a := integral2 (B.proj w.node) (B.sys 0) (w.axes ne z) z profile response regP regR
  rw [plane_eq] at a
  refine a.2.ge.trans (integral_mono a.1 ok ?_)
  intro x
  refine le_trans (le_of_eq ?_) (keep B z.2.1 z.2.2 x (w.targets B ne z x) (w.key ne z)
    (w.inj ne z) (fun _ hp => w.lands B ne z hp))
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [key,reduce,first,second,signed]

#print axioms off_bound
end Hit

end Window
end
end Klein.Spline.Deck.Patches
