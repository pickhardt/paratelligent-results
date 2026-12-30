import RQuotBase

/-! Identifying the topological quotient of the cut model. The centered
lifts supply projective points, and the adjunction vector gives continuous
representatives even at tile boundaries. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory ComplexTest Symmetry.Canonical Finset Topology
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 30000

namespace Disks
variable {S : Type} [TopologicalSpace S] [MeasurableSpace S]
  {μ : Measure S} {d : Trivialization μ} (b : Disks d)

def projection (x : S) : KleinCurve :=
  ofCone (b.p x) ⟨(b.frame x).ne,(b.frame x).curve⟩

theorem project_eq (x y : S) :
    b.projection x = b.projection y ↔ SamePoint (b.p x) (b.p y) :=
  ofCone_eq _ _

theorem project_form (x : S) : b.projection x = ofCone (b.forms.v x) (b.vertex x) := by
  symm
  exact (ofCone_eq _ _).mpr ⟨_,(b.frame x).nonzero,rfl⟩

theorem project_continuous : Continuous b.projection := by
  have e : b.projection = fun x => ofCone (b.forms.v x) (b.vertex x) := funext b.project_form
  rw [e]
  exact continuous_ofCone b.forms.continuous b.vertex

theorem project_surjective : Function.Surjective b.projection := by
  rintro ⟨_,p,h,rfl⟩
  obtain ⟨x,r,hr,e⟩ := b.onto p h.1 h.2
  exact ⟨x, (ofCone_eq _ h).mpr ⟨r,hr,e⟩⟩

variable [CompactSpace S]

theorem quotient : IsQuotientMap b.projection :=
  b.project_continuous.isClosedMap.isQuotientMap b.project_continuous b.project_surjective

def glued : Quotient (Setoid.ker b.projection) ≃ₜ KleinCurve :=
  IsQuotientMap.homeomorph (f := ⟨b.projection,b.project_continuous⟩) b.quotient

theorem glued_mk (x : S) : b.glued (Quotient.mk _ x) = b.projection x := rfl

theorem descent {Y : Type} [TopologicalSpace Y] (f : S → Y) (c : Continuous f)
    (seams : ∀ x y, SamePoint (b.p x) (b.p y) → f x = f y) :
    ∃! g : KleinCurve → Y, Continuous g ∧ ∀ x, g (b.projection x) = f x := by
  let m : C(S,KleinCurve) := ⟨b.projection,b.project_continuous⟩
  let u : C(S,Y) := ⟨f,c⟩
  have h : IsQuotientMap m := b.quotient
  have r : Function.FactorsThrough u m :=
    fun x y e => seams x y ((b.project_eq x y).mp e)
  refine ⟨h.lift u r,⟨(h.lift u r).continuous,?_⟩,?_⟩
  · intro x
    exact DFunLike.congr_fun (h.lift_comp u r) x
  · rintro g ⟨_,eg⟩
    funext p
    obtain ⟨x,rfl⟩ := b.project_surjective p
    exact (eg x).trans (DFunLike.congr_fun (h.lift_comp u r) x).symm

#print axioms quotient
#print axioms glued
#print axioms descent
end Disks
end
end Klein.Stability.Tiles.Triangulation
