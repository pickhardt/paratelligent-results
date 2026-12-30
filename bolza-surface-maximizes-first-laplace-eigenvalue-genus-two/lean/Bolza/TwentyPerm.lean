import TwentyNormal
import NineteenActionTable

/-! # A permutation action on the ninety-six labels

Each step permutes the six centers, and the adjustment within its
target fiber is a word in two permutations of the sixteen sectors.
The distinguished words send the base label to every label. -/
namespace Bolza.Quasi.Mirrors.Flag
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 15000

private theorem move_inj (i : Letter) :
    Function.Injective (fun j => (move i j).1) := by
  have test : ∀ a : Fin 3, ∀ b c : Fin 6, (move a b).1 = (move a c).1 → b = c := by
    decide
  exact fun {b c} => test i b c

private theorem flip_inj : Function.Injective flip := by
  apply Function.LeftInverse.injective (g:=flip)
  intro k
  fin_cases k <;> rfl

private theorem rot_inj : Function.Injective rot := by
  apply Function.LeftInverse.injective (g:=![7,0,1,2,3,4,5,6,15,8,9,10,11,12,13,14])
  intro k
  fin_cases k <;> rfl

theorem advance_inj (w : Word) : Function.Injective (advance w) := by
  induction w with
  | nil => exact fun {_ _} h => h
  | cons i w ih =>
    intro a b h
    by_cases hi : i = 0
    · simp only [advance,if_pos hi] at h
      exact ih (flip_inj h)
    · simp only [advance,if_neg hi] at h
      exact ih (rot_inj h)

theorem step_inj (i : Letter) : Function.Injective (step i) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  have fst := congrArg Prod.fst h
  have h₁ : a = c := move_inj i fst
  subst c
  exact Prod.ext rfl (advance_inj (move i a).2 (congrArg Prod.snd h))

theorem next_bijective (i : Letter) : Function.Bijective (next i) :=
  split.symm.bijective.comp ((Finite.injective_iff_bijective.mp (step_inj i)).comp split.bijective)

def perm (i : Fin 3) : Equiv.Perm (Fin 96) :=
  Equiv.ofBijective (next i) (next_bijective i)

theorem perm_apply (i : Fin 3) (k : Fin 96) : perm i k = next i k := rfl

theorem split_index (w : Word) : split (Mirrors.index perm w) = run step w (0,0) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [Mirrors.index,perm_apply,next,Equiv.apply_symm_apply,ih,run]

theorem run_tail (k : Fin 16) : run step (tail k) (0,0) = (0,k) := by
  fin_cases k <;> rfl

theorem run_head (j : Fin 6) (k : Fin 16) : run step (head j) (0,k) = (j,k) := by
  fin_cases j <;> rfl

theorem reaches (k : Fin 96) : Mirrors.index perm (word k) = k := by
  apply split.injective
  rw [split_index,word,form,run_append,run_tail,run_head]

theorem word_injective : Function.Injective word :=
  Function.LeftInverse.injective (g:=Mirrors.index perm) reaches

theorem index_normal (w : Word) : Mirrors.index perm w = normal w := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [Mirrors.index,perm_apply,ih,normal]

theorem normal_word (k : Fin 96) : normal (word k) = k :=
  (index_normal (word k)).symm.trans (reaches k)

#print axioms next_bijective
#print axioms reaches
end
end Bolza.Quasi.Mirrors.Flag
