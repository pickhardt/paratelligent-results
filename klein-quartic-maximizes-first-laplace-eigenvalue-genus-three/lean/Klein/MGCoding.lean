import MGReflected
import LCHits
/-! # Reading changes of sheet along a primitive geodesic

Use the same covering plane as the short curve argument.
A fundamental-domain section need not be continuous. Its label at
a point on the lifted primitive is fixed by freeness. -/
namespace Klein.Pants.Weave
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

namespace Paving
open Strip
variable {l : ℕ → ℝ} {a : Surface l} {rank : ℕ → ℕ}
  {d : Deck a} {c g q : Mark.L} {x : Point}

open Primitive.Lifted
variable {C : Cycles l} {D : Weave.Deck C.surface}


structure Coding (D : Weave.Deck C.surface) where
  origin : C.Point
  identify : D.Γ ≃ C.Deck
  compose : ∀ u v z, C.act origin (identify (u*v)) z =
    C.act origin (identify u) (C.act origin (identify v) z)
  free : ∀ z, upper z → Function.Injective (fun u => C.act origin u z)
  sectionPt : C.Point → Space
  normalized : ∀ x, upper (sectionPt x)
  sectionProj : ∀ x, C.proj origin (sectionPt x) = x
  lifted : ℕ → ℝ → Space
  plane : ∀ i t, upper (lifted i t)
  over : ∀ i t, C.proj origin (lifted i t) = C.path i t
  translate : ∀ i t, lifted i (t+l i) = C.act origin (identify (D.axis i)) (lifted i t)

namespace Coding
variable (z : Coding D)

theorem labelExists (i : ℕ) (t : ℝ) :
    ∃ u : D.Γ, C.act z.origin (z.identify u) (z.sectionPt (C.path i t)) = z.lifted i t := by
  obtain ⟨v,h⟩ := C.orbit z.origin _ _ (z.normalized _) (z.plane i t)
    ((z.sectionProj (C.path i t)).trans (z.over i t).symm)
  exact ⟨z.identify.symm v,by rw [Equiv.apply_symm_apply,h]⟩

def sheet (i : ℕ) (t : ℝ) := Classical.choose (z.labelExists i t)

theorem atPoint (i : ℕ) (t : ℝ) :
    C.act z.origin (z.identify (z.sheet i t)) (z.sectionPt (C.path i t)) = z.lifted i t :=
  Classical.choose_spec (z.labelExists i t)

theorem period (i : ℕ) (t : ℝ) : z.sheet i (t+l i) = D.axis i * z.sheet i t := by
  apply z.identify.injective
  apply z.free _ (z.normalized (C.path i t))
  have h := z.atPoint i (t+l i)
  rw [C.primitive i t,z.translate] at h
  exact h.trans (by dsimp only; rw [z.compose,z.atPoint])

theorem signed (i : ℕ) (t : ℝ) (e : ℤ) (he : Mark.Sign e) :
    z.sheet i (t+e*l i) = D.axis i ^ e * z.sheet i t := by
  rcases he with rfl|rfl
  · simp [z.period]
  · simp only [Int.cast_neg,Int.cast_one,neg_mul,one_mul,zpow_neg_one]
    have h := z.period i (t + -l i)
    rw [neg_add_cancel_right] at h
    exact (eq_inv_mul_iff_mul_eq.mpr h.symm)

def change (i : ℕ) (r s : ℝ) := (z.sheet i r)⁻¹ * z.sheet i s

theorem meet (i : ℕ) (r s t : ℝ) :
    z.change i r s * z.change i s t = z.change i r t := by
  simp only [change,mul_assoc,mul_inv_cancel_left]

#print axioms signed
end Coding
end Paving
end
end Klein.Pants.Weave
