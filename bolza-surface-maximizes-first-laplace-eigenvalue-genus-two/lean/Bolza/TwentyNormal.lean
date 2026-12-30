import TwentyWords

/-! # Reduction of every word in the three generators

Each entry records the new center and a word in its stabilizer.
The same table therefore acts on a surface and on every family of
coefficients satisfying the relations. -/
namespace Bolza.Quasi.Mirrors.Flag
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

def move (i : Letter) (j : Fin 6) : Fin 6 × Word :=
  if i = 0 then
    ![(0,[0]),(1,[0]),(3,[]),(2,[]),(4,[1,1,1,1,0]),(5,[1,1,1,1,0])] j
  else if i = 1 then
    ![(0,[1]),(2,[]),(4,[]),(1,[0]),(3,[1,1,1,1,0]),(5,[1,1,1])] j
  else
    ![(1,[]),(0,[]),(2,[0,1]),(3,[0,1]),(5,[]),(4,[])] j

def advance : Word → Fin 16 → Fin 16
  | [], k => k
  | i :: w, k => if i = 0 then flip (advance w k) else rot (advance w k)

def step (i : Letter) (p : Place) : Place :=
  ((move i p.1).1, advance (move i p.1).2 p.2)

def next (i : Letter) (k : Fin 96) := split.symm (step i (split k))

def normal : Word → Fin 96
  | [] => 0
  | i :: w => next i (normal w)

variable {X : Type} {g : Letter → X → X} (a : Relations (g 0) (g 1) (g 2))
include a

theorem head_step (i : Letter) (j : Fin 6) (x : X) :
    g i (run g (head j) x) =
      run g (head (move i j).1) (run g (move i j).2 x) := by
  fin_cases i <;> fin_cases j
  · rfl
  · exact a.fc _
  · rfl
  · exact a.ff _
  · change g 0 (g 1 (g 1 (g 2 x))) = g 1 (g 1 (g 2 (g 1 (g 1 (g 1 (g 1 (g 0 x)))))))
    rw [a.fr,a.fr,a.rr,a.fc,a.cr4]
  · change g 0 (g 2 (g 1 (g 1 (g 2 x)))) = g 2 (g 1 (g 1 (g 2 (g 1 (g 1 (g 1 (g 1 (g 0 x))))))))
    rw [a.fc,a.fr,a.fr,a.rr,a.fc,a.cr4,a.cr4,a.cr4]
  · rfl
  · rfl
  · rfl
  · change g 1 (g 0 (g 1 (g 2 x))) = g 2 (g 0 x)
    rw [a.fr,a.rr,a.fc]
  · change g 1 (g 1 (g 1 (g 2 x))) = g 0 (g 1 (g 2 (g 1 (g 1 (g 1 (g 1 (g 0 x)))))))
    rw [a.cr4,a.fr,a.fr,a.rr,a.fr,a.rr,a.fr,a.rr,a.fr,a.rr,a.fc,a.ff]
  · exact a.pole _
  · rfl
  · exact a.cc _
  · exact a.crc _
  · change g 2 (g 0 (g 1 (g 2 x))) = g 0 (g 1 (g 2 (g 0 (g 1 x))))
    rw [← a.fc,a.crc]
  · rfl
  · exact a.cc _

private theorem shift_tail (w : Word) (h : ∀ i ∈ w, i = 0 ∨ i = 1)
    (k : Fin 16) (x : X) :
    run g w (run g (tail k) x) = run g (tail (advance w k)) x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [run,ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    rcases h i (List.mem_cons_self ..) with rfl|rfl
    · exact flip_step a _ _
    · exact spin_step a _ _

omit a in
private theorem letters (i : Letter) (j : Fin 6) :
    ∀ b ∈ (move i j).2, b = 0 ∨ b = 1 := by
  fin_cases i <;> fin_cases j <;> decide

theorem act_step (i : Letter) (k : Fin 96) (x : X) :
    g i (run g (word k) x) = run g (word (next i k)) x := by
  unfold word next form
  rw [Equiv.apply_symm_apply,run_append,run_append,head_step a,shift_tail a _ (letters _ _)]
  rfl

theorem reduce (w : Word) (x : X) : run g w x = run g (word (normal w)) x := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [run,ih,act_step a]; rfl

#print axioms head_step
#print axioms act_step
#print axioms reduce
end Bolza.Quasi.Mirrors.Flag
