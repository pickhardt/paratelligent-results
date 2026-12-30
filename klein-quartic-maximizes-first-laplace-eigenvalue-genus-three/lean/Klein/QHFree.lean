import QTransport

/-! A single point with unique projective representative detects the
permutation of the cut surface, because the chamber action is free. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory ComplexTest Symmetry.Canonical ComplexColumn
open Symmetry.Projective
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 28000
variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S] [MeasurableSpace B]
  {μ : Measure S} [IsFiniteMeasure μ] {ν : Measure B} [IsFiniteMeasure ν]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {g : ℝ}
  {a : Triangulation H μ ν g} {d : Trivialization μ} {b : Disks d}
attribute [local instance] Atlas.Chamber.measurable

theorem Carries.separate {k l : Symmetry.G} {A B' : M}
    (hk : Carries a b k A) (hl : Carries a b l B')
    (sk : (item k).sign = true) (sl : (item l).sign = true)
    (regular : ∃ x : S, ∀ y, SamePoint (b.p y) (b.p x) → y=x)
    (eq : ∀ p : Triple, p ≠ 0 → klein p=0 → SamePoint (paint A p) (paint B' p)) : k = l := by
  obtain ⟨x,hx⟩ := regular
  obtain ⟨y,hy⟩ := (a.move slides l).surjective x
  have hk' : SamePoint (b.p (a.move slides k y)) (paint A (orientTriple (item k).sign (b.p y))) :=
    (hk y).self_of_nhds
  have hl' : SamePoint (b.p (a.move slides l y)) (paint B' (orientTriple (item l).sign (b.p y))) :=
    (hl y).self_of_nhds
  rw [sk] at hk'
  rw [sl,hy] at hl'
  obtain ⟨r,hr,er⟩ : SamePoint (b.p (a.move slides k y)) (paint A (b.p y)) := hk'
  obtain ⟨s,hs,es⟩ : SamePoint (b.p x) (paint B' (b.p y)) := hl'
  obtain ⟨t,ht,et⟩ := eq _ (b.frame y).ne (b.frame y).curve
  have u : a.move slides k y = x := by
    apply hx
    refine ⟨r*t/s,div_ne_zero (mul_ne_zero hr ht) hs,?_⟩
    rw [er,es,et,smul_smul,smul_smul,div_mul_cancel₀ _ hs]
  have v (i : Symmetry.G) (e : a.move slides i y = x) :
      relative i (a.chamber.cut x).1 = (a.chamber.cut y).1 := by
    rw [← e, move, a.chamber.action_at]
    exact (relative i).apply_symm_apply _
  exact (column (a.chamber.cut x).1).1 ((v k u).trans (v l hy).symm)

#print axioms Carries.separate
end
end Klein.Stability.Tiles.Triangulation
