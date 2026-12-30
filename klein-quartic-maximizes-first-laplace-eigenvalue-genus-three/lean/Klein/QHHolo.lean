import QCAdjoint
import Mathlib.Analysis.Complex.CauchyIntegral

/-! On every immersion chart the residue is locally a quotient of two
polynomials by choosing a single transverse vector at the center.
This eliminates the potentially discontinuous choice of normal. -/
namespace Klein.Stability.Symmetry.Canonical
open Finset Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

theorem canonical_holo {D : Set ℂ} (op : IsOpen D) {p v : ℂ → Triple}
    (pH : ∀ i, DifferentiableOn ℂ (fun x => p x i) D)
    (vH : ∀ i, DifferentiableOn ℂ (fun x => v x i) D)
    (ht : ∀ x ∈ D, Tangent (p x) (v x)) (i : Fin 3) :
    DifferentiableOn ℂ (fun x => canonical (p x) (v x) i) D := by
  intro x hx
  have dp (j) := (pH j).differentiableAt (op.mem_nhds hx)
  have dv (j) := (vH j).differentiableAt (op.mem_nhds hx)
  let w := normal (p x)
  have n : dK (p x) w ≠ 0 := by rw [show dK (p x) w = 1 from normal_dK (ht x hx).ne]; norm_num
  have a : DifferentiableAt ℂ (fun y => dK (p y) w) x := by
    simp [dK,kleinGrad,Fin.sum_univ_three]
    fun_prop
  have b : DifferentiableAt ℂ (fun y => wedge (p y) (v y) w) x := by
    simp [wedge,det]
    fun_prop
  apply DifferentiableAt.differentiableWithinAt
  apply ((b.div a n).mul (dp i)).congr_of_eventuallyEq
  filter_upwards [op.mem_nhds hx,a.continuousAt.eventually_ne n] with y hy h
  change residue (p y) (v y) * p y i = wedge (p y) (v y) w / dK (p y) w * p y i
  rw [(ht y hy).adjunction,mul_div_cancel_right₀ _ h]

theorem canonical_cont {S : Type} [TopologicalSpace S] {p v : S → Triple}
    (pc : ∀ i, Continuous (fun x => p x i)) (vc : ∀ i, Continuous (fun x => v x i))
    (ht : ∀ x, Tangent (p x) (v x)) (i : Fin 3) :
    Continuous (fun x => canonical (p x) (v x) i) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let w := normal (p x)
  have n : dK (p x) w ≠ 0 := by rw [show dK (p x) w = 1 from normal_dK (ht x).ne]; norm_num
  have a : Continuous (fun y => dK (p y) w) := by
    simp [dK,kleinGrad,Fin.sum_univ_three]
    fun_prop
  have b : Continuous (fun y => wedge (p y) (v y) w) := by
    simp [wedge,det]
    fun_prop
  have c : ContinuousAt (fun y => dK (p y) w) x := a.continuousAt
  apply ((b.continuousAt.div c n).mul (pc i).continuousAt).congr_of_eventuallyEq
  filter_upwards [c.eventually_ne n] with y h
  change residue (p y) (v y) * p y i = wedge (p y) (v y) w / dK (p y) w * p y i
  rw [(ht y).adjunction,mul_div_cancel_right₀ _ h]

def velocity (p : ℂ → Triple) (x : ℂ) : Triple := fun j => deriv (fun z => p z j) x

variable {D : Set ℂ} (op : IsOpen D) {p : ℂ → Triple}
    (pH : ∀ i, DifferentiableOn ℂ (fun x => p x i) D)

include op pH

theorem velocity_holo (i : Fin 3) : DifferentiableOn ℂ (fun x => velocity p x i) D :=
  (pH i).deriv op

theorem klein_chain (x : ℂ) (hx : x ∈ D) :
    HasDerivAt (fun z => klein (p z)) (dK (p x) (velocity p x)) x := by
  have q (i : Fin 3) : HasDerivAt (fun z => p z i) (velocity p x i) x :=
    ((pH i).differentiableAt (op.mem_nhds hx)).hasDerivAt
  convert ((((q 0).pow 3).mul (q 1)).add (((q 1).pow 3).mul (q 2))).add
    (((q 2).pow 3).mul (q 0)) using 1
  simp [dK,kleinGrad,Fin.sum_univ_three]
  ring

theorem lift_tangent (ne : ∀ x ∈ D, p x ≠ 0) (curve : ∀ x ∈ D, klein (p x) = 0)
    (imm : ∀ x ∈ D, regular (p x) (velocity p x)) (x : ℂ) (hx : x ∈ D) :
    Tangent (p x) (velocity p x) := by
  refine ⟨ne x hx,curve x hx,?_,imm x hx⟩
  apply (klein_chain op pH x hx).unique
  apply (hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq
  filter_upwards [op.mem_nhds hx] with y hy using curve y hy

theorem lift_holo (ne : ∀ x ∈ D, p x ≠ 0) (curve : ∀ x ∈ D, klein (p x) = 0)
    (imm : ∀ x ∈ D, regular (p x) (velocity p x)) (i : Fin 3) :
    DifferentiableOn ℂ (fun x => canonical (p x) (velocity p x) i) D :=
  canonical_holo op pH (velocity_holo op pH) (lift_tangent op pH ne curve imm) i

#print axioms canonical_cont
#print axioms lift_holo
end
end Klein.Stability.Symmetry.Canonical
