import LFace
namespace Klein.Spline.Deck
open MeasureTheory Real Torus Axis
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000

namespace Patches
open Set

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {ell a b c : ℝ}

/-- Match the raw lifts in a full period strip and in each crossing
square. No cellwise change of variables enters these data. -/
structure Atlas (μ : Measure X) (ell a b c : ℝ) where
  marks : X → Marks
  axes : Axes a b c
  cylinder : Fin 3 → Projection μ ell
  crossing : Tag → Projection μ ell
  single : ∀ i, ∀ᵐ x ∂μ, (marks x).cyclic (sizes a b c i) (cylinder i) i x
  pair : ∀ t, ∀ᵐ x ∂μ, (marks x).face (axes t.1) (crossing t) t x

namespace Atlas
variable (A : Atlas μ ell a b c)
def d (x : X) := (A.marks x).lifts
variable [IsFiniteMeasure μ]

theorem single_integral (he : 3.92932 < ell) (k : Fin 3 × ℕ) (hi : k.2 ∈ Finset.range 15)
    (hl : sizes a b c k.1 / 2 ∈ box) (h : ℝ → ℝ) (ch : Continuous h) :
    Integrable (strip A.d k h) μ ∧ (∫ x, strip A.d k h x ∂μ) =
      (2*(∫ s, h s ∂unitMeasure)/6)*sizes a b c k.1 := by
  let u := A.cylinder k.1
  let B := Marks.tiles hl he hi
  have z := price_sum u B (h:=fun p => h p.1) (ch.comp continuous_fst) (f:=strip A.d k h) (by
    filter_upwards [A.single k.1,ae_all_iff.mpr (fun j => (B j).regular u)] with x a r
    exact (A.marks x).strip_sum k h hl he hi a r)
  refine ⟨z.1,z.2.trans ?_⟩
  simp only [B,Marks.tiles,Fermi.rectangle _ _ _ _ _ _ ch,Finset.sum_const,Finset.card_univ,
    Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul]
  norm_num
  ring

theorem pair_integral (he : 3.92932 < ell) (hl : ∀ i, sizes a b c i / 2 ∈ box)
    (t : Tag) (k : ℕ × ℕ) (hi : k ∈ Finset.range 15 ×ˢ Finset.range 15)
    (h : Plane → ℝ) (ch : Continuous h) :
    Integrable (block A.d t k h) μ ∧ (∫ x, block A.d t k h x ∂μ) =
      ∑ r : Bool, ∑ s : Bool, quadrant (A.axes t.1) k h r s := by
  let u := A.crossing t
  have hb : Face.supp (sizes a b c t.1 / 2) (sizes a b c (start t.1) / 2)
      (sizes a b c (stop t.1) / 2) := ⟨hl _,hl _,hl _⟩
  let B := Marks.plates (A.axes t.1) hb he k
  have z := price_sum u B ch (f:=block A.d t k h) (by
    filter_upwards [A.pair t,ae_all_iff.mpr (fun j => (B j).regular u)] with x a r
    exact (A.marks x).panel_sum t k h hb he hi a r)
  refine ⟨z.1,z.2.trans ?_⟩
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Patch.integrate _ _ ch]
  simp only [B,Marks.plates,Face.jacobian]
  rfl

#print axioms single_integral
#print axioms pair_integral
end Atlas

end Patches
end
end Klein.Spline.Deck
