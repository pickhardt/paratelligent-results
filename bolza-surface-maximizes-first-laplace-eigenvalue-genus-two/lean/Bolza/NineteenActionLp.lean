import NineteenActionMatrix

/-! # From surface symmetries to isometries of real L²

The action is specified on the original space. Pullback by the inverse
measurable equivalence proves surjectivity. All identities for raw
polynomials may ignore the triangle boundaries.
-/
namespace Bolza.Quasi.Mirrors
open MeasureTheory
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 10000

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

structure Frame (μ : Measure X) where
  g : Fin 3 → X ≃ᵐ X
  mp : ∀ i, MeasurePreserving (g i) μ μ

variable {d : ℕ} (a : Frame μ)

def Law (a : Frame μ) (p : Fin d → Lp ℝ 2 μ) (M : Mat d) : Prop :=
  ∀ i, ∀ᵐ z ∂μ, ∀ j, p j (a.g i z) = M i (fun k => p k z) j

namespace Frame

def pull (i : Fin 3) : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ := by
  refine LinearIsometryEquiv.ofSurjective (Lp.compMeasurePreservingₗᵢ ℝ (a.g i) (a.mp i)) ?_
  intro f
  let b := Lp.compMeasurePreserving (a.g i).symm ((a.mp i).symm (a.g i)) f
  refine ⟨b,Lp.ext ?_⟩
  have h : ∀ᵐ x ∂μ, b x = f ((a.g i).symm x) :=
    Lp.coeFn_compMeasurePreserving f ((a.mp i).symm (a.g i))
  filter_upwards [Lp.coeFn_compMeasurePreserving b (a.mp i),
    (a.mp i).quasiMeasurePreserving.ae h] with x e g
  exact e.trans (g.trans (congrArg f ((a.g i).symm_apply_apply x)))

theorem pull_ae (i : Fin 3) (f : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, a.pull i f x = f (a.g i x) :=
  Lp.coeFn_compMeasurePreserving f (a.mp i)

def act : List (Fin 3) → X → X
  | [],x => x
  | i::w,x => a.g i (act w x)

theorem preserves (w : List (Fin 3)) : MeasurePreserving (a.act w) μ μ := by
  induction w with
  | nil => exact MeasurePreserving.id μ
  | cons i w ih => exact (a.mp i).comp ih

end Frame

variable {a} {p : Fin d → Lp ℝ 2 μ} {M : Mat d}

theorem Law.word (h : Law a p M) (w : List (Fin 3)) :
    ∀ᵐ z ∂μ, ∀ j, p j (a.act w z) = transform M w (fun k => p k z) j := by
  induction w with
  | nil => exact Filter.Eventually.of_forall fun _ _ => rfl
  | cons i w ih =>
    filter_upwards [ih,(a.preserves w).quasiMeasurePreserving.ae (h i)] with z h₁ h₂
    intro j
    exact (h₂ j).trans (congrArg (fun v => M i v j) (funext h₁))

theorem Law.row (h : Law a p M) (i : Fin 3) (j : Fin d) :
    ∀ᵐ z ∂μ, a.pull i (p j) z = M i (fun k => p k z) j := by
  filter_upwards [a.pull_ae i (p j),h i] with z hz g
  exact hz.trans (g j)

theorem Law.same (h : Law a p M) (i : Fin 3) (j k : Fin d)
    (e : ∀ v, M i v j = v k) : a.pull i (p j) = p k := by
  apply Lp.ext
  filter_upwards [h.row i j] with z hz
  exact hz.trans (e _)

theorem Law.neg (h : Law a p M) (i : Fin 3) (j k : Fin d)
    (e : ∀ v, M i v j = -v k) : a.pull i (p j) = -p k := by
  apply Lp.ext
  filter_upwards [h.row i j,Lp.coeFn_neg (p k)] with z hz g
  exact hz.trans ((e _).trans g.symm)

theorem Law.mix (h : Law a p M) (i : Fin 3) (j k l : Fin d) (x y : ℝ)
    (e : ∀ v, M i v j = x*v k + y*v l) : a.pull i (p j) = x • p k + y • p l := by
  apply Lp.ext
  filter_upwards [h.row i j,Lp.coeFn_add (x • p k) (y • p l),
    Lp.coeFn_smul x (p k),Lp.coeFn_smul y (p l)] with z hz g s₁ s₂
  rw [hz,e,g,Pi.add_apply,s₁,s₂]
  rfl

#print axioms Law.word
#print axioms Law.mix
end
end Bolza.Quasi.Mirrors
