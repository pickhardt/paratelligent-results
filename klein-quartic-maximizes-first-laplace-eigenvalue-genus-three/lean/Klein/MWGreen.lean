import MWCompare
/-! Weak integration by parts is used on a single cyclic cover.
All three diagonal and all six mixed terms use the same energy. -/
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

variable {lam : ℝ} {W : Primitive.Weak lam C.Point} {A : Area W}

structure Pairing (A : Area W) where
  form : (C.Point → ℝ) → (C.Point → ℝ) → ℝ
  square : ∀ f, W.domain f → form f f = W.energy f
  test : ∀ f g, W.domain f → W.domain g → Integrable (fun x => f x*g x) A.μ
  linear : ∀ f g, W.domain f → W.domain g →
    W.domain (fun x => f x+g x) ∧ ∀ h, W.domain h →
      form h (fun x => f x+g x) = form h f + form h g

namespace Pairing
variable (D : Pairing A)
def responseLaw (f r : C.Point → ℝ) : Prop :=
  W.domain f ∧ ∀ h, W.domain h → Integrable (fun x => h x*r x) A.μ ∧
    (∫ x, h x*r x ∂A.μ) = (∫ x, h x*f x ∂A.μ) - D.form h f/G

theorem add {f r g s : C.Point → ℝ} (hf : D.responseLaw f r) (hg : D.responseLaw g s) :
    D.responseLaw (fun x => f x+g x) (fun x => r x+s x) := by
  letI := A.measurable
  obtain ⟨a,b⟩ := D.linear f g hf.1 hg.1
  refine ⟨a,fun h hh => ?_⟩
  obtain ⟨i,e⟩ := hf.2 h hh
  obtain ⟨j,q⟩ := hg.2 h hh
  simp only [mul_add]
  refine ⟨i.add j,?_⟩
  rw [integral_add i j,integral_add (D.test _ _ hh hf.1) (D.test _ _ hh hg.1),e,q,b h hh]
  ring

def green (f b : C.Point → ℝ) : Prop :=
  W.domain f ∧ ∀ h, W.domain h → Integrable (fun x => h x*b x) A.μ ∧
    (∫ x, h x*b x ∂A.μ) = -D.form h f

theorem law {f r b : C.Point → ℝ} (hf : D.green f b)
    (hr : ∀ x, r x = f x + b x/G) : D.responseLaw f r := by
  letI := A.measurable
  refine ⟨hf.1,fun h hh => ?_⟩
  obtain ⟨i,e⟩ := hf.2 h hh
  have j := D.test h f hh hf.1
  simp_rw [hr,mul_add,←mul_div_assoc]
  refine ⟨j.add (i.div_const G),?_⟩
  rw [integral_add j (i.div_const G),integral_div,e,neg_div,sub_eq_add_neg]
end Pairing

abbrev Local (A : Area W) := @Geometry l C A.measurable A.μ

/-- Test an even field on one normal cylinder against an arbitrary
function in the form domain. There is no assertion about pairs. -/
def Green (A : Area W) (D : Pairing A) (B : Local (C:=C) A) : Prop :=
  letI := A.measurable
  ∀ i (h : l i/2 ∈ box) f j b, Cylinder.Divergence f j b →
    D.green (B.single i h f) (B.single i h b)

theorem one_law (D : Pairing A) (B : Local (C:=C) A) (h : Green A D B)
    (i : ℕ) (hi : l i/2 ∈ box) :
    letI := A.measurable
    D.responseLaw (B.single i hi profile) (B.single i hi response) := by
  letI := A.measurable
  refine D.law (h i hi _ _ _ (Cylinder.coordinates smooth)) ?_
  intro x
  rw [←ident]
  unfold Geometry.single
  rw [Finset.sum_div,← Finset.sum_add_distrib]
  rfl

#print axioms one_law

end Window
end
end Klein.Spline.Deck.Patches
