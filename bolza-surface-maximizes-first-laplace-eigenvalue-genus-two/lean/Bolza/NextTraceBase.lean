import NextDeck

/-! # Arithmetic of normalized octagon translations -/
namespace Bolza.Quasi.Mirrors.Oct
noncomputable section
def root : ℝ := Real.sqrt 2

/-- The two embeddings of an integer of the quadratic field.
The last argument records its constant coefficient modulo two. -/
def Quad (x x' : ℝ) (r : ℤ) : Prop :=
  ∃ m n : ℤ, x = m + n*root ∧ x' = m - n*root ∧ m % 2 = r % 2

def Twin (z z' : ℂ) (r s : ℤ) : Prop := Quad z.re z'.re r ∧ Quad z.im z'.im s

def unimod (t : ℝ) (a b : ℂ) : Prop := ‖a‖^2 - t * ‖b‖^2 = 1
def first (t : ℝ) (a b c d : ℂ) := a*c + (t:ℂ)*b*star d
def second (a b c d : ℂ) := a*d + b*star c

structure Admissible (a b a' b' : ℂ) : Prop where
  diag : Twin a a' 1 0
  off : ∃ r, Twin b b' r r
  det : unimod (root-1) a b
  alt : unimod (-root-1) a' b'

def eval (a b z : ℂ) : ℂ :=
  (a*z + (Triangle.a:ℂ)*b) / ((Triangle.a:ℂ)*star b*z + star a)
end
end Bolza.Quasi.Mirrors.Oct
