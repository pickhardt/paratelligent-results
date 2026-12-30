import TwentyRelations

/-! # Ninety-six words, organized by the six disk centers

Each of the six representatives is followed by a rotation of the
base triangle, optionally preceded in its action by conjugation. -/
namespace Bolza.Quasi.Mirrors
abbrev Letter := Fin 3
abbrev Word := List Letter
namespace Flag
abbrev Place := Fin 6 × Fin 16
def split : Fin 96 ≃ Place := (@finProdFinEquiv 6 16).symm

def head (j : Fin 6) : Word :=
  ![[],[2],[1,2],[0,1,2],[1,1,2],[2,1,1,2]] j

def tail (k : Fin 16) : Word :=
  List.replicate (k.val % 8) 1 ++ if k.val < 8 then [] else [0]

def form (p : Place) := head p.1 ++ tail p.2
def word (i : Fin 96) := form (split i)
theorem word_zero : word 0 = [] := by rfl

def rot (k : Fin 16) : Fin 16 := ![1,2,3,4,5,6,7,0,9,10,11,12,13,14,15,8] k
def flip (k : Fin 16) : Fin 16 := ![8,15,14,13,12,11,10,9,0,7,6,5,4,3,2,1] k

variable {X : Type}
def run (g : Letter → X → X) : Word → X → X
  | [], x => x
  | i::w, x => g i (run g w x)

theorem run_append (g : Letter → X → X) (u v : Word) (x : X) :
    run g (u ++ v) x = run g u (run g v x) := by
  induction u <;> simp_all [run]

variable {g : Letter → X → X} (a : Relations (g 0) (g 1) (g 2))
include a
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000

theorem spin_step (k : Fin 16) (x : X) :
    g 1 (run g (tail k) x) = run g (tail (rot k)) x := by
  fin_cases k <;> first | rfl | exact a.rr _

theorem flip_step (k : Fin 16) (x : X) :
    g 0 (run g (tail k) x) = run g (tail (flip k)) x := by
  fin_cases k
  · change g 0 x = (g 0 x)
    rfl
  · change g 0 (g 1 x) = (g 1 (g 1 (g 1 (g 1 (g 1 (g 1 (g 1 (g 0 x))))))))
    simp only [a.fr,a.rr,a.ff]
  · change g 0 (g 1 (g 1 x)) = (g 1 (g 1 (g 1 (g 1 (g 1 (g 1 (g 0 x)))))))
    simp only [a.fr,a.rr,a.ff]
  · change g 0 (g 1 (g 1 (g 1 x))) = (g 1 (g 1 (g 1 (g 1 (g 1 (g 0 x))))))
    simp only [a.fr,a.rr,a.ff]
  · change g 0 (g 1 (g 1 (g 1 (g 1 x)))) = (g 1 (g 1 (g 1 (g 1 (g 0 x)))))
    simp only [a.fr,a.rr,a.ff]
  · change g 0 (g 1 (g 1 (g 1 (g 1 (g 1 x))))) = (g 1 (g 1 (g 1 (g 0 x))))
    simp only [a.fr,a.rr,a.ff]
  · change g 0 (g 1 (g 1 (g 1 (g 1 (g 1 (g 1 x)))))) = (g 1 (g 1 (g 0 x)))
    simp only [a.fr,a.rr,a.ff]
  · change g 0 (g 1 (g 1 (g 1 (g 1 (g 1 (g 1 (g 1 x))))))) = (g 1 (g 0 x))
    simp only [a.fr,a.rr,a.ff]
  · change g 0 (g 0 x) = x
    simp only [a.fr,a.rr,a.ff]
  · change g 0 (g 1 (g 0 x)) = (g 1 (g 1 (g 1 (g 1 (g 1 (g 1 (g 1 x)))))))
    simp only [a.fr,a.rr,a.ff]
  · change g 0 (g 1 (g 1 (g 0 x))) = (g 1 (g 1 (g 1 (g 1 (g 1 (g 1 x))))))
    simp only [a.fr,a.rr,a.ff]
  · change g 0 (g 1 (g 1 (g 1 (g 0 x)))) = (g 1 (g 1 (g 1 (g 1 (g 1 x)))))
    simp only [a.fr,a.rr,a.ff]
  · change g 0 (g 1 (g 1 (g 1 (g 1 (g 0 x))))) = (g 1 (g 1 (g 1 (g 1 x))))
    simp only [a.fr,a.rr,a.ff]
  · change g 0 (g 1 (g 1 (g 1 (g 1 (g 1 (g 0 x)))))) = (g 1 (g 1 (g 1 x)))
    simp only [a.fr,a.rr,a.ff]
  · change g 0 (g 1 (g 1 (g 1 (g 1 (g 1 (g 1 (g 0 x))))))) = (g 1 (g 1 x))
    simp only [a.fr,a.rr,a.ff]
  · change g 0 (g 1 (g 1 (g 1 (g 1 (g 1 (g 1 (g 1 (g 0 x)))))))) = (g 1 x)
    simp only [a.fr,a.rr,a.ff]

#print axioms spin_step
#print axioms flip_step
end Flag
end Bolza.Quasi.Mirrors
