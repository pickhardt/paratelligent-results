import LGOrbit
import LGPhysical

/-! # One physical marking gives the period data for every winding -/
namespace Klein.Pants.Weave
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 36400
variable {g c q : Mark.L}

open Strip
variable {l : ℕ → ℝ} {a : Surface l} {rank : ℕ → ℕ}
variable {d : Deck a} {x : Point}

namespace Tours
variable (s : Tours d c rank) (n : Primitive.Named g c q) (m : Match a g c q rank)

def periods (n : Primitive.Named g c q) (m : Match a g c q rank) (f : s.Reflection)
    (p : Positive x) (atlas : ∀ i < 15, Development.Assembly s x i) :
    Periods (Integral.witness n) a x 1 where
  positive := p
  transport := (f.related n m).change
  orientation u v := (f.related n m).preserves u v |>.trans (one_mul _).symm
  root j r := d.root (s.word j r)
  laps j r := d.laps (s.word j r)
  axial j r := d.length (s.word j r)
  homology := f.coordinate n m
  period j _ r _ := d.period (s.word j r)
  support i hi r v _ _ e := by
    apply congrArg d.root
    apply s.support
    intro t ht
    rw [show slots c (which i) = (List.range (count i)).map (here c i)
      from (Strip.check n).2 ⟨i,hi⟩] at ht
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
    exact e j (List.mem_range.mp hj)
  walk i hi r h := (atlas i hi).walk n hi r h

#print axioms periods

end Tours
end
end Klein.Pants.Weave

