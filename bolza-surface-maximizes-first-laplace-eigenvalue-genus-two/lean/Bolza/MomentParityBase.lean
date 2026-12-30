import MomentBase
import EighteenFirstMatrix

/-! # The three reflection generators and the compression tensor

The second reflection is the product of the clockwise eighth turn
and reflection in the real axis. Including this product aligns the
generators with the frame used for the compression. -/
namespace Bolza.Moment.State
open First
noncomputable section

def mirror (i : Fin 3) (s : State) : State :=
  if i = 1 then act 0 (act 1 s) else act i s

def axis (s : State) (a : ℂ) : Quad :=
  let v := fun i j => variation a (s.g i) (s.g j)
  ⟨v 0 0,v 1 1,v 2 2,v 1 2,v 2 0,v 0 1⟩

def axes (s : State) (evenPart : Bool) : Triple :=
  let a := if evenPart then s.plus else s.minus
  ⟨s.axis (a 0),s.axis (a 1),s.axis (a 2)⟩

variable {X : Type} (F : (X → ℝ) → ℝ)

def integralQuad (f : X → Quad) : Quad :=
  ⟨F (fun x => (f x).xx),F (fun x => (f x).yy),F (fun x => (f x).zz),
    F (fun x => (f x).yz),F (fun x => (f x).zx),F (fun x => (f x).xy)⟩

def integralAxes (f : X → State) (b : Bool) : Triple :=
  ⟨integralQuad F (fun x => ((f x).axes b).X),
   integralQuad F (fun x => ((f x).axes b).Y),
   integralQuad F (fun x => ((f x).axes b).Z)⟩

end
end Bolza.Moment.State
