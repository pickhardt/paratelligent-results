import ClassicalPairing
import ExactLoops
import IPeriodPair
import Markings

/-! Period vectors tested on every regular closed loop. The central
residue convention uses lifts with a germ at each endpoint. -/
namespace Bolza.Geo
open PC PC.Bilinear PC.MarkedCycles PeriodHodge MeasureTheory Filter Topology Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 16000

def FirstOn (q : Quintic) (F : Diff) : Prop :=
  (∃ f, q.FirstKind f ∧ F = SheetPair.form f) ∨ (q = Quintic.base ∧ FirstForm F)

def PeriodVector (c : IntegralHomology) (q : Quintic) (F : Diff) (z : Ambient) : Prop :=
  ∀ x y, RegularLoop q.f x y →
    (∑ k, (c.read q (q.loop x y) k : ℂ) * z k) =
      ∫ t in Set.Ioc (0:ℝ) 1, deriv x t * F (x t) (y t)

def PeriodPairing (c : IntegralHomology) : Prop :=
  ∀ q F G z w, FirstOn q F → FirstOn q G → PeriodVector c q F z → PeriodVector c q G w →
    SheetPair.Relation q.f F G z w

variable {c : IntegralHomology} {paths : ∀ p, Paths p}

theorem Natural.Primitives.vector (t : Natural.Primitives c paths)
    (p : Quintic) (f : ℂ → ℂ) (hf : p.FirstKind f) :
    PeriodVector c p (SheetPair.form f) ((paths p).period f) := by
  intro x y reg
  simpa only [SheetPair.form,mul_div_assoc] using t.integrate p f hf x y reg

theorem PeriodPairing.of_primitives (h : PeriodPairing c) (t : Natural.Primitives c paths)
    (p : Quintic) : (paths p).Pairing := by
  intro f g hf hg
  exact h p _ _ _ _ (.inl ⟨_,hf,rfl⟩) (.inl ⟨_,hg,rfl⟩)
    (t.vector _ _ hf) (t.vector _ _ hg)

private def vertical : Quintic.base.Curve → ℂ
  | none => 0
  | some p => p.val.2

private theorem vertical_aff {x y : ℂ} (h : y^2 = Quintic.base.f x) :
    vertical (Quintic.base.aff (x,y)) = y := by
  rw [Quintic.base.aff_eq (x,y) h]
  rfl

open Natural.Lift in
theorem HasPeriods.vector {f : Diff} {z : Ambient} (hz : HasPeriods c f z) :
    PeriodVector c Quintic.base f z := by
  intro x y r
  let u := vertical ∘ arc Quintic.base x y
  have eq (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : u t = y t := by
    rw [show u t = vertical (arc Quintic.base x y t) from rfl,
      arc_in _ _ _ t ht,vertical_aff (r.onCurve t ht)]
  have lift : ∀ t ∈ Icc (0:ℝ) 1, ∃ f : ℂ → ℂ, Branch f (x t) ∧ u =ᶠ[𝓝 t] f ∘ x := by
    intro t ht
    obtain ⟨a,h,g⟩ := Natural.Lift.sheet (q := Quintic.base) r t ht
    refine ⟨Natural.Lift.root Quintic.base x y t,⟨?_,a.differentiableAt,Eventually.of_forall g⟩,?_⟩
    · rw [h]
      exact r.nonzero t ht
    · filter_upwards [Natural.Lift.same (q := Quintic.base) r t ht] with z hz
      change vertical (arc Quintic.base x y z) = Natural.Lift.root Quintic.base x y t (x z)
      rw [hz,Function.comp_apply,Natural.Lift.chart,vertical_aff (g _)]
  have closed : u 1 = u 0 := by
    rw [eq 1 (by simp),eq 0 (by simp),r.closedY]
  have l : Quintic.base.loop x u = Quintic.base.loop x y := by
    funext t
    change Quintic.base.aff (x t,u t) = Quintic.base.aff (x t,y t)
    rw [eq t t.property]
  have e := hz ⟨x,u,r.diff,r.smooth,lift,r.closedX,closed⟩
  change (∑ k, (c.read Quintic.base (Quintic.base.loop x u) k : ℂ) * z k) =
    ∫ t in Ioc (0:ℝ) 1, deriv x t * f (x t) (u t) at e
  rw [l] at e
  refine e.trans (setIntegral_congr_fun measurableSet_Ioc ?_)
  intro t ht
  dsimp only
  rw [eq t (Ioc_subset_Icc_self ht)]

theorem PeriodPairing.central (h : PeriodPairing c) {f g : Diff} {z w : Ambient}
    (hf : FirstForm f) (hg : FirstForm g) (hz : HasPeriods c f z) (hw : HasPeriods c g w) :
    SheetPair.Relation Quintic.base.f f g z w :=
  h _ _ _ _ _ (.inr ⟨rfl,hf⟩) (.inr ⟨rfl,hg⟩) hz.vector hw.vector

#print axioms PeriodPairing.of_primitives
#print axioms PeriodPairing.central
end
end Bolza.Geo
