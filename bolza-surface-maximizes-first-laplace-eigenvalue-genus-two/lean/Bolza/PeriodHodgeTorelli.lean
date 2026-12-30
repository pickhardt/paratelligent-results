import PeriodHodgeLattice

/-! Equality of marked planes and the hypotheses of global Torelli.

Each curve uses a basis of H¹ over ℤ. In this basis the lattice is ℤ⁴,
its complexification is ℂ⁴, and holomorphic classes form a complex plane.
The complex change to the fixed Hodge basis of the reference curve need
not itself have integral entries. It is common to every marking and cancels
in the comparison of two lattices.
-/
namespace Bolza.PeriodHodge
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000

/-- The data from a polarized Hodge structure used in the argument. -/
structure Polarized where
  cup : Lattice →ₗ[ℤ] Lattice →ₗ[ℤ] ℤ
  hol : Submodule ℂ Ambient
  rank : Module.finrank ℂ hol = 2

/-- An integral isomorphism preserving the polarization and the Hodge
filtration. The other Hodge summand is automatically preserved, since
the complexification commutes with complex conjugation. -/
structure Polarized.Isom (A B : Polarized) where
  change : Change
  pairing : ∀ u v, A.cup u v = B.cup (change u) (change v)
  hodge : ∀ x, x ∈ A.hol ↔ Change.complexify change x ∈ B.hol

theorem Polarized.Isom.antiholomorphic {A B : Polarized} (i : A.Isom B) (x : Ambient) :
    (fun j => conj (x j)) ∈ A.hol ↔
    (fun j => conj (Change.complexify i.change x j)) ∈ B.hol := by
  rw [i.hodge, Change.real]

/-- The external theorem is to be applied with X the isomorphism classes
of smooth genus-two curves and cohom the polarized Hodge data of H¹. -/
def ClassicalTorelli {X : Type} (cohom : X → Polarized) : Prop :=
  ∀ x y, Nonempty ((cohom x).Isom (cohom y)) → x = y

def symplectic (u v : Lattice) : ℤ :=
  u 0*v 2 + u 1*v 3 - u 2*v 0 - u 3*v 1

structure Atlas (S X : Type) where
  forget : S → X
  cohom : X → Polarized
  mark : S → Change
  reference : Ambient ≃ₗ[ℂ] Cohom
  polarized : ∀ s u v, (cohom (forget s)).cup u v = symplectic (mark s u) (mark s v)

namespace Atlas
variable {S X : Type} (a : Atlas S X)

def coordinate (s : S) : Ambient ≃ₗ[ℂ] Cohom :=
  (Change.complexify (a.mark s)).trans a.reference

def periods (s : S) : Plane :=
  (a.cohom (a.forget s)).hol.map (a.coordinate s).toLinearMap

theorem rank (s : S) : Module.finrank ℂ (a.periods s) = 2 :=
  ((a.coordinate s).finrank_map_eq _).trans (a.cohom _).rank

theorem mem (s : S) (x : Ambient) :
    a.coordinate s x ∈ a.periods s ↔ x ∈ (a.cohom (a.forget s)).hol := by
  constructor
  · rintro ⟨v,hv,he⟩
    exact (a.coordinate s).injective he ▸ hv
  · exact fun hx => ⟨x,hx,rfl⟩

def compare (s t : S) : Change := (a.mark s).trans (a.mark t).symm

theorem cancel (s t : S) (x : Ambient) :
    a.coordinate t (Change.complexify (a.compare s t) x) = a.coordinate s x := by
  have eq := Change.comp (a.mark s) (a.mark t).symm
  change a.reference (Change.extend (a.mark t)
    (Change.extend ((a.mark s).trans (a.mark t).symm) x)) =
    a.reference (Change.extend (a.mark s) x)
  rw [← eq,LinearMap.comp_apply]
  exact congrArg a.reference (Change.inv (a.mark t).symm _)

def isom (s t : S) (e : a.periods s = a.periods t) :
    (a.cohom (a.forget s)).Isom (a.cohom (a.forget t)) where
  change := a.compare s t
  pairing := by
    intro u v
    rw [a.polarized,a.polarized]
    simp only [compare,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  hodge := by
    intro x
    rw [← a.mem s,← a.mem t,a.cancel,e]

theorem equal (tor : ClassicalTorelli a.cohom) (s t : S) (e : a.periods s = a.periods t) :
    a.forget s = a.forget t := tor _ _ ⟨a.isom s t e⟩

#print axioms isom
#print axioms equal
end Atlas

variable {H U V Y W : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [AddCommGroup W] [Module ℝ W]

/-- The realization supplies the form representatives in the common
reference coordinates. The hypotheses state the period of a harmonic
representative, invariance by addition of an exact differential, and
regularity for weakly holomorphic differentials. -/
structure Realization (d : PeriodHodge H U V Y W) (S X : Type) where
  atlas : Atlas S X
  deform : H → S
  rep : (U × V) → Cohom → Prop
  harmonic : ∀ (i : Fin 2) (v : V), v ∈ d.K →
    rep (d.eta i,v) (Pi.single i 1, fun j => d.cup (d.eta j) v)
  exactForm : ∀ b c, rep b c → ∀ w, rep (b + (d.del w,d.bar w)) c
  regular : ∀ h, ‖h‖ ≤ 0.033 → ∀ x c, rep (x,d.M h x) c →
    c ∈ atlas.periods (deform h)

namespace Realization
variable {S X : Type} {d : PeriodHodge H U V Y W} (a : Realization d S X)

def marking (tor : ClassicalTorelli a.atlas.cohom) : Marking d S X where
  forget := a.atlas.forget
  periods := a.atlas.periods
  deform := a.deform
  rank := a.atlas.rank
  rep := a.rep
  harmonic := a.harmonic
  exactForm := a.exactForm
  regular := a.regular
  torelli := a.atlas.equal tor

theorem identify [CompleteSpace U] (tor : ClassicalTorelli a.atlas.cohom) (disk : d.Disk)
    (s : S) (Z : Y) (target : a.atlas.periods s = d.periodPlane Z)
    {h : H} (hh : ‖h‖ < 0.033) (eq : d.F h = Z) :
    a.atlas.forget (a.deform h) = a.atlas.forget s :=
  (a.marking tor).tore disk s Z target hh eq

#print axioms marking
#print axioms identify
end Realization
end
end Bolza.PeriodHodge
