import NextDeckBase

/-! # Homogeneous coordinates for a conjugation check -/
namespace Bolza.Quasi.Mirrors.Oct
open Triangle (a)
noncomputable section
abbrev Pair := ℂ × ℂ
def slide (j : Fin 8) (v : Pair) : Pair :=
  (v.1 + dir j * v.2, v.2 + dir (-j) * v.1)
def reflect (v : Pair) : Pair :=
  ((a:ℂ) * v.2 - v.1, v.2 - (a:ℂ) * v.1)
def walk : List (Fin 8) → Pair → Pair
  | [],v => v
  | j::l,v => slide j (walk l v)
def scale (j : Fin 8) : ℂ :=
  ![1,(a:ℂ)^2,-(a:ℂ)^4,(a:ℂ)^2,1,(a:ℂ)^2,-(a:ℂ)^4,(a:ℂ)^2] j
def scaled (c : ℂ) (v : Pair) : Pair := (c*v.1, c*v.2)
def Projective (j : Fin 8) : Prop :=
  ∀ v : Pair, walk (conjugates j) (reflect v) = scaled (scale j) (reflect (slide (-j) v))
end
end Bolza.Quasi.Mirrors.Oct
