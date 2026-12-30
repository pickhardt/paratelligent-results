import TwentyAntipodes

/-! # Congruences on the six disk centers

The rotation and circular mirror permute the vertices of an octahedron.
Any identification compatible with these permutations identifies an
opposite pair, hence in particular the two vertices numbered 1 and 4. -/

namespace Bolza.Quasi.Mirrors.Flag
set_option maxHeartbeats 2200000
set_option maxRecDepth 11000

theorem six_injective {X : Type} (v : Fin 6 → X) (r c : X → X)
    (rot : ∀ j, r (v j) = v (move 1 j).1)
    (ref : ∀ j, c (v j) = v (move 2 j).1)
    (ne : v 1 ≠ v 4) : Function.Injective v := by
  have r0 : r (v 0) = v 0 := rot 0
  have r1 : r (v 1) = v 2 := rot 1
  have r2 : r (v 2) = v 4 := rot 2
  have r4 : r (v 4) = v 3 := rot 4
  have r3 : r (v 3) = v 1 := rot 3
  have r5 : r (v 5) = v 5 := rot 5
  have c0 : c (v 0) = v 1 := ref 0
  have c5 : c (v 5) = v 4 := ref 5
  have step {x y u w : X} (a : r x = u) (b : r y = w) (e : x = y) : u = w :=
    a.symm.trans ((congrArg r e).trans b)
  have d12 : v 1 ≠ v 2 := fun e => ne (e.trans (step r1 r2 e))
  have d31 : v 3 ≠ v 1 := fun e => d12 (step r3 r1 e)
  have d43 : v 4 ≠ v 3 := fun e => d31 (step r4 r3 e)
  have d24 : v 2 ≠ v 4 := fun e => d43 (step r2 r4 e)
  have d14 := ne
  have d23 : v 2 ≠ v 3 := fun e => ne (step r2 r3 e).symm
  have d01 : v 0 ≠ v 1 := fun e => d12 (e.symm.trans (step r0 r1 e))
  have d03 : v 0 ≠ v 3 := fun e => d01 (step r0 r3 e)
  have d04 : v 0 ≠ v 4 := fun e => d03 (step r0 r4 e)
  have d02 : v 0 ≠ v 2 := fun e => d04 (step r0 r2 e)
  have d15 : v 1 ≠ v 5 := fun e => d12 (e.trans (step r1 r5 e).symm)
  have d35 : v 3 ≠ v 5 := fun e => d15 (step r3 r5 e)
  have d45 : v 4 ≠ v 5 := fun e => d35 (step r4 r5 e)
  have d25 : v 2 ≠ v 5 := fun e => d45 (step r2 r5 e)
  have d05 : v 0 ≠ v 5 := fun e => ne (c0.symm.trans ((congrArg c e).trans c5))
  intro i j eq
  fin_cases i <;> fin_cases j <;> try rfl
  · exact absurd eq d01
  · exact absurd eq d02
  · exact absurd eq d03
  · exact absurd eq d04
  · exact absurd eq d05
  · exact absurd eq d01.symm
  · exact absurd eq d12
  · exact absurd eq d31.symm
  · exact absurd eq d14
  · exact absurd eq d15
  · exact absurd eq d02.symm
  · exact absurd eq d12.symm
  · exact absurd eq d23
  · exact absurd eq d24
  · exact absurd eq d25
  · exact absurd eq d03.symm
  · exact absurd eq d31
  · exact absurd eq d23.symm
  · exact absurd eq d43.symm
  · exact absurd eq d35
  · exact absurd eq d04.symm
  · exact absurd eq d14.symm
  · exact absurd eq d24.symm
  · exact absurd eq d43
  · exact absurd eq d45
  · exact absurd eq d05.symm
  · exact absurd eq d15.symm
  · exact absurd eq d25.symm
  · exact absurd eq d35.symm
  · exact absurd eq d45.symm

#print axioms six_injective
end Bolza.Quasi.Mirrors.Flag
