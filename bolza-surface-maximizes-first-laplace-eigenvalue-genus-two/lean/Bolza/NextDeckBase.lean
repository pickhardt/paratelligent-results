import TwentyLiftDeck

/-! # The eight directed side pairings of a regular octagon -/
namespace Bolza.Quasi.Mirrors.Oct
noncomputable section
def shift (u z : ℂ) := (z+u)/(1+star u*z)
def dir (j : Fin 8) : ℂ := spin^[j.val] (axialOffset : ℂ)
def move (j : Fin 8) (z : ℂ) := shift (dir j) z
def path : List (Fin 8) → ℂ → ℂ
  | [],z => z
  | j::l,z => move j (path l z)
def conjugates : Fin 8 → List (Fin 8) :=
  ![[4],[1,4],[1,6,3],[0,3],[0],[0,5],[7,2,5],[7,4]]
end
end Bolza.Quasi.Mirrors.Oct
