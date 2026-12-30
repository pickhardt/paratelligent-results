import LGAction

/-! # The full circuit from one base development

At each crossing choose the based peripheral loop transported
through the remaining seams. Its translation acts by inserting
a single full turn before the current seam. -/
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

def run (b : ℕ → Mat) (w : List ℕ) := w.foldr (fun j B => mul (b j) B) unit

def Insert (D : Action d) (b : ℕ → Mat) (u : ℕ → d.Γ) (t : ℕ → ℝ) : Mark.L → Prop
 | [] => True
 | j::w => PS (mul (run b (j::w)) (D.R (u j)))
      (mul (diagonal (t j)) (run b (j::w))) ∧ Insert D b u t w

theorem splice (D : Action d) (b : ℕ → Mat) (u : ℕ → d.Γ) (t : ℕ → ℝ)
    (k : ℕ → ℤ) (w : Mark.L) (h : Insert D b u t w) :
    PS (mul (run b w) (D.R ((w.map fun j => u j ^ k j).prod)))
      (run (fun j => mul (diagonal (k j*t j)) (b j)) w) := by
  induction w with
  | nil => simpa only [run,List.foldr_nil,List.map_nil,List.prod_nil,mleft] using D.one
  | cons j w ih =>
    rw [Insert] at h
    rw [List.map_cons,List.prod_cons]
    refine ((D.product _ _).left _).trans ?_
    rw [← assoc]
    refine ((D.power h.1 (k j)).right _).trans ?_
    simp only [run,List.foldr_cons,assoc]
    simpa only [run,assoc] using ((ih h.2).left (b j)).left (diagonal (k j*t j))

def chain (x : Point) (i : ℕ) (s : ℕ → ℝ) (r : Lift) (j : ℕ) : Mat :=
  mul (diagonal (halfTurn x i j r)) (boost (s j))

def gen (f : Tours d c rank) (i j : ℕ) :=
  f.loop (which i) (here c i j) ^ (-flow c (which i) (here c i j))

def before (x : Point) (i : ℕ) (s : ℕ → ℝ) :=
  chain x i s (fun _ => base (which i))

def stretch (x : Point) (i j : ℕ) := 2*x (Box.Tetra.cuff (Box.Tetra.edge i j))

structure Assembly (f : Tours d c rank) (x : Point) (i : ℕ) where
  D : Action d
  seam : ℕ → ℝ
  pos : ∀ j < count i, 0 ≤ seam j
  pants : ∀ j < count i, Peripheral
    (x (Box.Tetra.cuff (Box.Tetra.edge i j)))
    (x (Box.Tetra.cuff (Box.Tetra.edge i (j+1))))
    (x (Box.Tetra.cuff (other (Box.Tetra.edge i j) (Box.Tetra.edge i (j+1))))) (seam j)
  initial : PS (D.R (f.initial (which i))) (run (before x i seam) (List.range (count i)))
  crossings : Insert D (before x i seam) (gen f i) (stretch x i) (List.range (count i))

#print axioms splice
end Development
end
end Klein.Pants.Weave

