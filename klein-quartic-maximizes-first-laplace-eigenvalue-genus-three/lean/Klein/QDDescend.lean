import QDGlue
import QDMeromorphic

/-! Descent to homogeneous functions on the affine cone. A lift over
each point is chosen once. The gluing argument shows the resulting
value is independent of that choice. -/
namespace Klein.Stability.Tiles.Triangulation
open Symmetry.Canonical Filter Topology Jets
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 29000
open MeasureTheory ComplexTest
variable {S : Type} [TopologicalSpace S] [MeasurableSpace S]
  {μ : Measure S} {d : Trivialization μ}
namespace Disks
variable (b : Disks d)

theorem vertex (x : S) : Cone (b.forms.v x) :=
  ⟨(b.frame x).basepoint,(b.frame x).canonical_curve⟩

theorem lifts (p : Triple) (h : Cone p) :
    ∃ z : S × ℂ, z.2 ≠ 0 ∧ p = z.2 • b.forms.v z.1 := by
  obtain ⟨x,t,ht,e⟩ := b.covers p h.1 h.2
  exact ⟨(x,t⁻¹),inv_ne_zero ht,by simp only [e,inv_smul_smul₀ ht]⟩

def descend : harmonicSpace d →ₗ[ℝ] (Triple → ℂ) := by
  classical
  refine {
    toFun := fun q p => if h : Cone p then
      (b.lifts p h).choose.2 ^ 2 * readField q (b.lifts p h).choose.1 else 0
    map_add' := ?_
    map_smul' := ?_ }
  · intro x y
    funext p
    by_cases h : Cone p <;> simp [h,readField,mul_add]
  · intro a x
    funext p
    by_cases h : Cone p <;> simp [h,readField,bel,direct_value,mul_left_comm]

variable (m : Meets b) (q : harmonicSpace d)
include m

theorem value (x : S) (c : ℂ) (hc : c ≠ 0) :
    b.descend q (c • b.forms.v x) = c ^ 2 * readField q x := by
  classical
  have h : Cone (c • b.forms.v x) :=
    ⟨smul_ne_zero hc (b.vertex x).1,by rw [klein_smul,(b.vertex x).2,mul_zero]⟩
  let z := (b.lifts _ h).choose
  have hz : z.2 ≠ 0 ∧ c • b.forms.v x = z.2 • b.forms.v z.1 :=
    (b.lifts _ h).choose_spec
  have e : b.forms.v x = (c⁻¹*z.2) • b.forms.v z.1 := by
    rw [←smul_smul,←hz.2,inv_smul_smul₀ hc]
  rw [b.agree m q x z.1 _ (mul_ne_zero (inv_ne_zero hc) hz.1) e]
  simp only [descend,LinearMap.coe_mk,AddHom.coe_mk,dif_pos h]
  change z.2^2 * readField q z.1 = _
  rw [←mul_assoc,←mul_pow,mul_inv_cancel_left₀ hc]

theorem homogeneous (p : Triple) (h : Cone p) (c : ℂ) (hc : c ≠ 0) :
    b.descend q (c • p) = c ^ 2 * b.descend q p := by
  obtain ⟨⟨x,r⟩,hr,e⟩ := b.lifts p h
  change p = r • b.forms.v x at e
  rw [e,smul_smul,b.value m q _ _ (mul_ne_zero hc hr),b.value m q _ _ hr,mul_pow,mul_assoc]

theorem detect (h : ∀ p, Cone p → b.descend q p = 0) : q = 0 := by
  ext x
  have e := b.value m q x 1 one_ne_zero
  rw [one_smul,one_pow,one_mul,h _ (b.vertex x)] at e
  exact (bel (d.orientation x)).injective (e.symm.trans (map_zero _).symm)

end Disks
end
end Klein.Stability.Tiles.Triangulation
