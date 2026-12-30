import LCChord

/-! # The boundary permutation at three four-valent crossings

Encode each of the six arcs by its carrier and one bit. Follow the
cyclic order of carriers in one direction. The turning rule at a
crossing is a bijection between the two incoming and two outgoing
choices. In the reverse direction it is the opposite bijection.
Choosing the other orientation of the surface toggles all three
bits. Hence one direction has two triangular circuits. The reverse
direction visits all six arcs. -/
namespace Klein.Primitive
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 24000

namespace Lifted
variable {l : ℕ → ℝ}

namespace Darts
abbrev Arc := Fin 3 × Bool
abbrev Code := Bool × Bool × Bool

def e (q : Code) (i : Fin 3) := if i=0 then q.1 else if i=1 then q.2.1 else q.2.2
def next (q : Code) (d : Bool) (x : Arc) : Arc :=
  (x.1+1,x.2 ^^ e q x.1 ^^ d)

def A (q : Code) (d : Bool) (x : Bool) : List Arc :=
  [(0,x),next q d (0,x),next q d (next q d (0,x))]
def H (q : Code) (d : Bool) := (A q (!d) false ++ A q (!d) true).reverse
def circuit (q : Code) (d : Bool) (w : List Arc) : Bool :=
  decide (w.map (next q d) = w.rotate 1)

theorem trace : ∀ q : Code, ∃ d : Bool,
    circuit q d (A q d false) = true ∧ circuit q d (A q d true) = true ∧
    circuit q (!d) (H q d).reverse = true := by decide +kernel

def canonical : List Arc := [(0,false),(0,true),(1,false),(1,true),(2,false),(2,true)]

theorem cover (q : Code) (d : Bool) :
    (A q d false ++ A q d true).Perm canonical ∧ (H q d).Perm canonical := by
  have h : ∀ q : Code, ∀ d : Bool, (A q d false ++ A q d true).Perm canonical := by
    decide +kernel
  exact ⟨h _ _, List.reverse_perm _ |>.trans (h q (!d))⟩

theorem each {M : Type} [AddCommMonoid M] (q : Code) (d x : Bool) (f : Fin 3 → M) :
    ((A q d x).map (fun a => f a.1)).sum = f 0 + f 1 + f 2 := by
  change f 0 + (f 1 + (f 2 + 0)) = _
  rw [add_zero,add_assoc]

theorem split {M : Type} [AddCommMonoid M] (q : Code) (d : Bool) (f : Arc → M) :
    ((A q d false).map f).sum + ((A q d true).map f).sum =
      (f (0,false)+f (0,true)) + (f (1,false)+f (1,true)) + (f (2,false)+f (2,true)) := by
  rw [← List.sum_append,← List.map_append,((cover q d).1.map f).sum_eq]
  simp [canonical,add_assoc]

theorem around {M : Type} [AddCommMonoid M] (q : Code) (d : Bool) (f : Arc → M) :
    ((H q d).map f).sum =
      (f (0,false)+f (0,true)) + (f (1,false)+f (1,true)) + (f (2,false)+f (2,true)) := by
  rw [((cover q d).2.map f).sum_eq]
  simp [canonical,add_assoc]

#print axioms cover
#print axioms trace
end Darts

end Lifted
end
end Klein.Primitive
