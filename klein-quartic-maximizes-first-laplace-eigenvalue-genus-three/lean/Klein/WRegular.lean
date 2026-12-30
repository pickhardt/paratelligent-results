import WRead
import WLow
import WJets
import VRecenter

/-! # First eigenfunctions on the disk

Regularity of the finitely many basis eigenfunctions at the first
positive level is inherited by the entire eigenspace. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 36000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {d : Domain H μ ν} {g : ℝ}
open Hurwitz DeckFrame _root_.Metric

namespace ScalarRead
variable (a : ScalarRead d)

def Regular (z : H) : Prop :=
  ∃ v : ℂ → ℝ, ContDiffOn ℝ 1 v (ball (0:ℂ) 1) ∧
    (∀ y t, ‖y‖ < 1 → ‖t‖ < 1 → Related gamma y t → v y = v t) ∧
    (∀ x : Faces, a.value z x = v (place x.1 x.2.val)) ∧
    ∀ (x : Faces) (b : Bool), (if b then a.dy z x else a.dx z x) =
      rgradient (v ∘ place x.1) x.2.val b

private theorem line {v : ℂ → ℝ} (c : ContDiffOn ℝ 1 v (ball (0:ℂ) 1))
    (x : Faces) (b : Bool) :
    HasDerivAt (fun t => v (place x.1 (Jet.along x.2.val b t)))
      (rpartialLine b (v ∘ place x.1) x.2.val) 0 := by
  have u := place_in x.1 x.2.property.1
  have dv : DifferentiableAt ℝ v (place x.1 x.2.val) :=
    (c.differentiableOn le_rfl).differentiableAt
      (isOpen_ball.mem_nhds (by simpa [mem_ball] using u))
  have h := (dv.comp _ (place_diff _ x.2.property.1)).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (Jet.affine x.2.val (Jet.direction b)) (by simp)
  exact h.differentiableAt.hasDerivAt

private def regularSpace : Submodule ℝ H where
  carrier := {z | a.Regular z}
  zero_mem' := by
    refine ⟨fun _ => 0,contDiffOn_const,fun _ _ _ _ _ => rfl,?_,?_⟩
    · intro x; simp
    · intro x b; simp [rgradient,rpartialLine,Function.comp_def]
  add_mem' := by
    rintro z w ⟨v,dv,iv,mv,gv⟩ ⟨u,du,iu,mu,gu⟩
    refine ⟨fun t => v t + u t,dv.add du,?_,?_,?_⟩
    · exact fun y t hy ht h => congrArg₂ (· + ·) (iv _ _ hy ht h) (iu _ _ hy ht h)
    · intro x; simp only [map_add,Pi.add_apply,mv x,mu x]
    · intro x b
      have e : rpartialLine b ((fun t => v t + u t) ∘ place x.1) x.2.val =
          rpartialLine b (v ∘ place x.1) x.2.val + rpartialLine b (u ∘ place x.1) x.2.val :=
        ((line dv x b).add (line du x b)).deriv
      simp only [map_add,Pi.add_apply,rgradient,e,mul_add]
      have ev := gv x b
      have eu := gu x b
      unfold rgradient at ev eu
      rw [←ev,←eu]
      split <;> rfl
  smul_mem' := by
    rintro c z ⟨v,dv,iv,mv,gv⟩
    refine ⟨fun t => c * v t,contDiffOn_const.mul dv,?_,?_,?_⟩
    · exact fun y t hy ht h => congrArg (c * ·) (iv _ _ hy ht h)
    · intro x; simp only [map_smul,Pi.smul_apply,smul_eq_mul,mv x]
    · intro x b
      have e : rpartialLine b ((fun t => c * v t) ∘ place x.1) x.2.val =
          c * rpartialLine b (v ∘ place x.1) x.2.val :=
        ((line dv x b).const_mul c).deriv
      simp only [map_smul,Pi.smul_apply,smul_eq_mul,rgradient,e]
      have ev := gv x b
      unfold rgradient at ev
      rw [mul_left_comm,←ev]
      split <;> rfl

theorem regular_span [CompleteSpace H] (b : ScalarBasis d g)
    (h : ∀ i, b.scalar.eigen i = g → a.Regular (b.mode i))
    (z : H) (hz : d.calculus.global z) (e : d.lap z = g • d.u z) : a.Regular z := by
  have sub : Submodule.span ℝ (Set.range (fun i : {j // b.scalar.eigen j = g} => b.mode i.val))
      ≤ a.regularSpace := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact h _ i.property
  exact sub (b.span z hz e)

#print axioms regular_span
end ScalarRead
end
end Klein.Stability.Tiles.Triangulation.Standard

