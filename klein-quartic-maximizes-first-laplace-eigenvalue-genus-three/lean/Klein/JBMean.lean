import JBPolar
import JBSpectral
/-! # Vanishing of all constant-mode coefficients

For each coordinate of the monomial representation a canonical
stabilizer acts by the same nontrivial cube root. The mean is
invariant under this transformation. -/
namespace Klein.Stability
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 28000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
namespace Tiles
open Column

def stabilizer (i : ℕ) : Column.G :=
  if i=7 then ⟨1,0,0,2⟩ else ⟨1,(3*i)%7,0,4⟩

theorem fixed : ∀ i : Fin 8, stabilizer i.val ∈ Column.group ∧
    (stabilizer i.val).perm i.val = (i.val,1) := by decide +kernel

theorem phase_nontrivial : parameters 5 ≠ 1 := by
  intro h
  have v := congrArg Complex.im h
  simp only [parameters,geoPhase,Complex.exp_ofReal_mul_I_im,Complex.one_im] at v
  exact (sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])).ne' v

variable {S : Type} [MeasurableSpace S] {μ : Measure S}
    {c : Calculus H} {g : ℝ} {s : Expansion c g}

structure Equivariant (μ : Measure S) (s : Expansion c g) (f : H) (chart : S → Disk) where
  transport : S → Vec ≃ₗᵢ[ℂ] Vec
  move : Column.G → S ≃ᵐ S
  iso : ∀ a ∈ Column.group, MeasurePreserving (move a) μ μ
  equivariant : ∀ a ∈ Column.group, ∀ i j : Fin 8, (a.perm i).1 = j →
    ∀ᵐ x ∂μ, transport (move a x) (F (chart (move a x)).z) j =
      (parameters 5)^((a.perm i).2) * transport x (F (chart x).z) i
  constants : ∀ i, s.eigen i = 0 →
    (∀ k : Fin 8, (∫ x, transport x (F (chart x).z) k ∂μ) = 0) →
    s.coeff (c.u f) i = 0

namespace Equivariant
variable {f : H} {chart : S → Disk} (a : Equivariant μ s f chart)

theorem mean (k : Fin 8) : (∫ x, a.transport x (F (chart x).z) k ∂μ) = 0 := by
  let u (x : S) := a.transport x (F (chart x).z) k
  let r := stabilizer k.val
  have h : r ∈ Column.group := (fixed k).1
  have e : (∫ x, u x ∂μ) = parameters 5 * ∫ x, u x ∂μ := by
    calc
      _ = ∫ x, u (a.move r x) ∂μ := ((a.iso r h).integral_comp' u).symm
      _ = ∫ x, parameters 5 * u x ∂μ := by
        apply integral_congr_ae
        filter_upwards [a.equivariant r h k k (by rw [show r.perm k = _ from (fixed k).2])] with x hx
        simpa only [u,show r.perm k = _ from (fixed k).2,pow_one] using hx
      _ = _ := integral_const_mul _ _
  have ne : 1 - parameters 5 ≠ 0 := sub_ne_zero.mpr phase_nontrivial.symm
  exact (mul_eq_zero.mp (show (1-parameters 5)*(∫ x, u x ∂μ) = 0 by
    rw [sub_mul,one_mul,← e,sub_self])).resolve_left ne

include a in
theorem zero : s.operators.constant (c.u f) = 0 :=
  (s.atLevel _ _ _).mpr (fun i h => a.constants i h a.mean)

#print axioms zero
end Equivariant
end Tiles
end
end Klein.Stability
