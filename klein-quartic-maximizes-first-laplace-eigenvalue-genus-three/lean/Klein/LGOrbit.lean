import LGChain

/-! # Building the positive perpendicular walk on the deck axis -/
namespace Klein.Pants.Weave
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 36400
variable {g c q : Mark.L}

open Strip Box.Spin
variable {l : ℕ → ℝ} {a : Surface l} {rank : ℕ → ℕ}
variable {d : Deck a} {x : Point}
namespace Development
namespace Assembly
variable {f : Tours d c rank} {i : ℕ} (A : Assembly f x i) (n : Primitive.Named g c q)
  (hi : i < 15) (r : Lift) (ok : Legal c (which i) r)

theorem snoc (a : ℕ → Mat) (j : ℕ) :
    run a (List.range (j+1)) = mul (run a (List.range j)) (a j) := by
  rw [List.range_succ]
  induction List.range j with
  | nil => exact (mright _).trans (mleft _).symm
  | cons k u ih =>
    change mul (a k) (run a (u ++ [j])) = mul (mul (a k) (run a u)) (a j)
    rw [ih,assoc]

include hi n ok A in
theorem walk :
    Nonempty (Walk x i (fun j => r (here c i j)) (d.length (f.word (which i) r))) := by
  let C := chain x i A.seam (fun j => r (here c i j))
  let B := run C (List.range (count i))
  obtain ⟨F,I,u,v,e⟩ := A.D.axis (f.word (which i) r)
  have q := A.realize n hi r ok
  have p : Nonnegative B := A.nonneg r (fun _ h => List.mem_range.mp h)
  have z : 0 ≤ trace B := add_nonneg (p _ _) (p _ _)
  have finish := PS.normalize u v z ((q.symm.left F).trans e)
  refine ⟨⟨fun k => mul F (run C (List.range k)), I, ?_, ?_, A.seam,
    (fun j hj => hex (A.pants j hj)), ?_, ?_⟩⟩
  · change mul I (mul F unit) = _
    rw [mright,u]
  · change mul (mul F unit) I = _
    rw [mright,v]
  · intro j hj
    dsimp only
    rw [snoc]
    simp only [C,chain,same _ (A.pos j hj),assoc]

  · change mul F B = mul _ (mul F unit)
    rw [mright,finish]

#print axioms walk
end Assembly
end Development
end
end Klein.Pants.Weave

