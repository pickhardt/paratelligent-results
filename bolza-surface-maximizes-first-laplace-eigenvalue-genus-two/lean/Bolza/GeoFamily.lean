import GeoSheets
import GeoBilinearPeriods

/-! The topological markings are changes of integral symplectic basis.
The map to the normalized complex basis is calculated here. The
unmarked points X are intended to be isomorphism classes of curves. -/
namespace Bolza.Geo
open PC PeriodHodge
open Complex (I)
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

structure Marked (X : Type) where
  point : X
  change : Change
  symp : ∀ u v, symplectic u v = symplectic (change u) (change v)

def trivial {X : Type} (x : X) : Marked X :=
  ⟨x,LinearEquiv.refl ℤ Lattice,fun _ _ => rfl⟩

/-- The classical Torelli implication in integral symplectic bases. -/
def Torelli {X : Type} (F : X → PeriodSpace) : Prop :=
  ∀ x y : X, ∀ m : Change, (∀ u v, symplectic u v = symplectic (m u) (m v)) →
    (∀ z, z ∈ (F x).hol ↔ Change.complexify m z ∈ (F y).hol) → x = y

structure Family (X : Type) where
  fiber : X → PeriodSpace
  base : X
  γ : Curves
  meromorphic : Bilinear.Data (evaluate γ)
  regular : ∀ f, Bilinear.Holomorphic f →
    Bilinear.rawPeriods meromorphic.basis f ∈ (fiber base).hol
  riemann : ∀ f g, Bilinear.Holomorphic f → Bilinear.Holomorphic g →
    cross (Bilinear.rawPeriods meromorphic.basis f)
      (bar (Bilinear.rawPeriods meromorphic.basis g)) = -2 * I * twoSheets f g

namespace Family
variable {X : Type} (F : Family X)

def ref : Reference where
  γ := F.γ
  raw j := F.meromorphic.raw j.val
  values j i := congrFun (F.meromorphic.comparison ⟨j.val,by omega⟩) i

theorem base_form (j : Fin 2) : F.ref.raw j ∈ (F.fiber F.base).hol :=
  F.regular _ (Bilinear.monic_holomorphic j.val j.isLt)

theorem canonical : F.ref.Canonical where
  iso i j := (F.fiber F.base).riemann _ (F.base_form i) _ (F.base_form j)
  gram i j := by
    have e : cross (F.ref.raw i) (bar (F.ref.raw j)) =
        -2 * I * twoSheets (Bilinear.monic i.val) (Bilinear.monic j.val) :=
      F.riemann _ _ (Bilinear.monic_holomorphic _ i.isLt) (Bilinear.monic_holomorphic _ j.isLt)
    rw [e,monic_normalization]

def atlas : Atlas (Marked X) X where
  forget := Marked.point
  cohom x := (F.fiber x).polarized
  mark s := s.change
  reference := F.ref.marking
  polarized s := s.symp

def pairing : Riemann F.atlas where
  factor := factor
  normalized _ _ := (F.canonical.pairing _ _).trans (congrArg (factor * ·) (cross_int _ _))
  isotropic x u hu v hv := ((F.fiber x).extend u v).trans
    ((F.fiber x).riemann _ hu _ hv)

theorem base_read (j : Fin 2) :
    F.atlas.coordinate (trivial F.base) (F.ref.raw j) = (Pi.single j Fixed.scale,0) := by
  have id : Change.extend (trivial F.base).change = LinearMap.id := by
    apply Change.ext
    intro v
    rw [Change.on_lattice]
    rfl
  change F.ref.marking (Change.extend (trivial F.base).change (F.ref.raw j)) = _
  rw [id,LinearMap.id_apply,F.ref.raw_read]

theorem basis (j : Fin 2) :
    (Pi.single j 1,0) ∈ F.atlas.periods (trivial F.base) := by
  have p := (F.atlas.mem (trivial F.base) _).mpr (F.base_form j)
  rw [F.base_read] at p
  have q := (F.atlas.periods (trivial F.base)).smul_mem Fixed.scale⁻¹ p
  have eq : Fixed.scale⁻¹ • ((Pi.single j Fixed.scale : PeriodHodge.Pair),(0:PeriodHodge.Pair)) =
      (Pi.single j 1,0) := by
    apply Prod.ext
    · funext i
      by_cases e : i = j <;> simp [Pi.single_apply,e,Fixed.scale_ne]
    · simp
  rw [eq] at q
  exact q

theorem torelli (t : Torelli F.fiber) : ClassicalTorelli F.atlas.cohom := by
  rintro x y ⟨m⟩
  exact t x y m.change m.pairing m.hodge

#print axioms canonical
#print axioms pairing
#print axioms basis
#print axioms torelli
end Family
end
end Bolza.Geo
