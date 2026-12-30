import LGSplice
import LGOrdered

/-! # The deck element of an arbitrary lift -/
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

theorem run_congr (a b : ℕ → Mat) (w : Mark.L) (h : ∀ j ∈ w, a j = b j) :
    run a w = run b w := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    change mul (a j) (run _ _) = mul (b j) (run _ _)
    rw [h j List.mem_cons_self,ih (fun _ p => h _ (List.mem_cons_of_mem _ p))]

theorem nonneg {w : Mark.L} (h : ∀ j ∈ w, j < count i) :
    Nonnegative (run (chain x i A.seam (fun j => r (here c i j))) w) := by
  induction w with
  | nil => exact Nonnegative.unit
  | cons j w ih =>
    exact (nonnegative _ _ (A.pos _ (h _ List.mem_cons_self))).mul
      (ih (fun _ p => h _ (List.mem_cons_of_mem _ p)))

include hi n ok
theorem realize :
    PS (A.D.R (f.word (which i) r))
      (run (chain x i A.seam (fun j => r (here c i j))) (List.range (count i))) := by
  let k := fun j => spin (which i) r (here c i j)
  let v := List.range (count i)
  have e :
      (slots c (which i)).map (f.letter (which i) r) = v.map (fun j => gen f i j ^ k j) := by
    rw [show slots c (which i) = v.map (here c i) from (Strip.check n).2 ⟨i,hi⟩,List.map_map]
    exact List.map_congr_left fun j _ => by
      simp only [Function.comp_apply,Tours.letter,gen,k,← zpow_mul,neg_mul,mul_comm]
  rw [Tours.word,e]
  refine (A.D.product _ _).trans ((A.initial.right _).trans ?_)
  have b := splice _ _ _ _ k _ A.crossings
  refine b.trans (Or.inl (run_congr _ _ _ ?_))
  intro j hj
  have hp := (visited (r:=r) n hi (List.mem_range.mp hj)).1
  have t : (r (here c i j):ℝ) = base (which i) + 2*(k j:ℝ) := by
    exact_mod_cast (Strip.parity ok _ hp)
  simp only [before,chain,←assoc,add,halfTurn,stretch,t]
  ring_nf

#print axioms realize
end Assembly
end Development
end
end Klein.Pants.Weave

