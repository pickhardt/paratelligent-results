import GeoWeakCup

/-! Identifying the classes of weakly closed differentials of deformed type.

Pulling back holomorphic forms gives representatives of the target plane.
By weak closedness and pointwise symmetry of the Beltrami pairing, every
closed form of the same type annihilates this plane. This proves the
assertion about cohomology classes without a regularity theorem for weak
solutions of the Beltrami equation. -/
namespace Bolza.PeriodHodge.Surface
noncomputable section
set_option maxHeartbeats 1000000
variable {H U V W : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (d : Surface H U V W)

/-- The input concerns only representatives of actual holomorphic
classes on the deformed curve, pulled back to the reference surface. -/
structure Pullback (S X : Type) where
  atlas : Atlas S X
  deform : H → S
  base : S
  baseBasis : ∀ i : Fin 2, (Pi.single i 1,0) ∈ atlas.periods base
  forms : ∀ h, ‖h‖ ≤ 0.033 → ∀ c ∈ atlas.periods (deform h),
    ∃ y : U, d.WeakClosed (y,d.M h y) ∧ d.cohom (y,d.M h y) = c

namespace Pullback
variable {d} {S X : Type} (p : Pullback d S X)

theorem annihilate (h : H) (hh : ‖h‖ ≤ 0.033) (x : U)
    (hx : d.WeakClosed (x,d.M h x)) :
    ∀ c ∈ p.atlas.periods (p.deform h), omega (d.cohom (x,d.M h x)) c = 0 := by
  apply orthogonal_of_real
  intro c hc
  obtain ⟨y,hy,rfl⟩ := p.forms h hh c hc
  exact d.beltrami_cup_re h x y hx hy

theorem isotropic (h : H) (hh : ‖h‖ ≤ 0.033) :
    PC.CupIsotropic (p.atlas.periods (p.deform h)) := by
  intro c hc b hb
  obtain ⟨x,hx,rfl⟩ := p.forms h hh c hc
  exact sub_eq_zero.mp (p.annihilate h hh x hx b hb)

/-- Membership follows from the dimension and nondegeneracy of the
intersection pairing. No smoothness of the input differential is assumed. -/
theorem regular (h : H) (hh : ‖h‖ ≤ 0.033) (x : U) (hx : d.WeakClosed (x,d.M h x)) :
    d.cohom (x,d.M h x) ∈ p.atlas.periods (p.deform h) :=
  mem_of_orthogonal (p.atlas.rank _) (p.isotropic h hh) (p.annihilate h hh x hx)

def deformation : Deformation d S X where
  atlas := p.atlas
  deform := p.deform
  base := p.base
  baseBasis := p.baseBasis
  regular := p.regular

#print axioms regular
#print axioms deformation
end Pullback
end
end Bolza.PeriodHodge.Surface
