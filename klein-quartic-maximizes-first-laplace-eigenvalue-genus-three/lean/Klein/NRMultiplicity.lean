import NRFaithful
/-! The real character of the symmetric square on the preserving
subgroup and its antilinear extensions matches the pair of Fano
modules. Each normalized character pairing is exactly one. -/

namespace Klein.Stability.Symmetry.Canonical
open Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6900000
set_option maxRecDepth 32000
open Klein.Column (group)
open Tiles.Atlas
open Fano (E0)
open scoped ComplexConjugate

namespace Special
open ComplexColumn (item)
variable (a : Special)
def chi (g : G) := a.system.realTrace (item g)

theorem comparison (g : G) :
    a.chi g = (∑ i, (Fano.six true).R g i i) + (∑ i, (Fano.six false).R g i i) := by
  rw [Six.character,Six.character]
  exact a.system.quadratic g

theorem multiplicity (s : Bool) :
    (∑ g, a.chi g * ∑ i, (Fano.six s).R g i i)/336 = 1 := by
  let T := Projective.table Projective.relative Projective.unit
  have h (b : Bool) : (∑ g, weight b (Projective.cls g)*weight b (Projective.cls g)) = 336 := by
    have w := T.norm b 0
    simpa only [T,Projective.table,Projective.start] using w
  have e : (∑ g, weight true (Projective.cls g)*weight false (Projective.cls g)) = 0 := by
    have w := T.mixed 0
    simpa only [T,Projective.table,Projective.start] using w
  have d : (∑ g, weight false (Projective.cls g)*weight true (Projective.cls g)) = 0 :=
    (sum_congr rfl fun _ _ => mul_comm _ _).trans e
  simp only [chi,System.quadratic,Six.character,Projective.table,add_mul,sum_add_distrib]
  cases s <;> simp [d,h,e]
#print axioms comparison
#print axioms multiplicity
end Special

end
end Klein.Stability.Symmetry.Canonical

