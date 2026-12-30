import LBAction
import LBMeasure
import JBDisk

/-! # The action on the disjoint union of triangles

Zero eigenspaces are constant vectors. Their coefficients are fixed
linear combinations of the coordinate integrals. This is the only
spectral fact used by the averaging calculation. -/
namespace Klein.Stability.Tiles.Atlas
open MeasureTheory Real Finset Klein.Column
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S : Type} [MeasurableSpace S] {μ : Measure S} {c : Calculus H} {g : ℝ}

def Constants (μ : Measure S) (a : Expansion c g) (r : H →ₗ[ℝ] S → Vec) :=
  ∀ i, a.eigen i = 0 → ∃ q : Fin 8 → ℂ, ∀ z, a.coeff z i =
    ∑ j, (q j * ∫ x, r z x j ∂μ).re

namespace Chamber
variable (a : Chamber μ)

def pointAt (x : S) := a.point (a.cut x).2
def UAt (x : S) := carrier (a.cut x).1

def equivariance (s : Expansion c g) (f : H) (r : H →ₗ[ℝ] S → Vec)
    (h : Constants μ s r)
    (v : ∀ᵐ x ∂μ, r (c.u f) x = a.UAt x (F (diskCoord (a.pointAt x)))) :
    Equivariant μ s f (fun x => Tiles.chart (a.pointAt x)) where
  transport := a.UAt
  move k := a.action (translate k)
  iso k _ := a.iso _
  equivariant := by
    intro k hk i j hij
    apply Filter.Eventually.of_forall
    intro x
    change carrier (a.cut (a.action (translate k) x)).1
      (F (diskCoord (a.point (a.cut (a.action (translate k) x)).2))) j =
      _ * (carrier (a.cut x).1 (F (diskCoord (a.point (a.cut x).2)))) i
    rw [a.action_at]
    dsimp only
    rw [translate_act k hk,show j = perm k hk i from Fin.ext hij.symm,move]
  constants := by
    intro i hi z
    obtain ⟨q,u⟩ := h i hi
    rw [u]
    apply sum_eq_zero
    intro j _
    have eq : (∫ x, r (c.u f) x j ∂μ) = 0 :=
      (integral_congr_ae (v.mono fun _ hx => congrArg (fun w : Vec => w j) hx)).trans (z j)
    rw [eq,mul_zero,Complex.zero_re]

#print axioms equivariance
end Chamber

end
end Klein.Stability.Tiles.Atlas

