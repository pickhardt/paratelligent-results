import NKlein

/-! # Wolpert's formula from one crossing
The walls permute the 21 curves and change the sign of the symplectic product
of two length gradients. All crossings are equivalent, and the products of the
pairs without crossing vanish by symmetry. So the 21 by 21 matrix of products
is determined by its value at a single crossing. -/
namespace Klein.Core.Cylinder
open MeasureTheory Real Set
open Klein.Stability Klein.Stability.Tiles.Triangulation Klein.Stability.Tiles.Triangulation.Standard
open Klein.Stability.Tiles.Triangulation.Standard.MirrorCut Klein.Stability.Tiles.Triangulation.Standard.Broken
open Klein.Stability.Symmetry.Canonical Klein.Stability.ComplexTest Klein.Stability.ComplexColumn Klein.Stability.Symmetry.Fano Klein.Stability.Symmetry.Projective
open scoped UpperHalfPlane MatrixGroups ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 35000
local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}

/-- For each pair of curves, a word in the walls: to the first crossing for a
crossing pair, and to a pair of the opposite sign otherwise. -/
def pairWord (i j : Fin 21) : List (Fin 3) := ((([[[],[],[0],[0,2,1],[1,0,2,0,1],[0,2,1,0],[0,1,0,2,0,1],[0,1,0,2,0,1,0],[0,1,0,2,0,1,0],[0],[1,0,2,0,1,0,1,0,2,0,1],[1,0,1,0,2,1,0,1,0,1],[0,2,1,0,1,0,2,0,1],[0,1,0,2,0,1,0],[1,0,2,0,1,0,1,0,2,0,1],[0,1,0,1,0,2,1,0,1,0,1,0],[1,0,1,0,2,0,1,0,1,0,2,0],[0,2,1,0,1,0,2,0,1,0],[1,0,2,0,1],[2,0,1,0,2,1,0,1,0,2],[0]],[[],[],[0,2],[0,1],[0,2,1,0,1],[0,2,0],[1,0,1],[1,0,1,0,2,0,1,0,1],[0,1,0,2,0,1,0,1],[0,1,0,2,0],[0,2,0,1,0,1,0,2,0],[0,2,0],[0,2,0,1,0,1,0,2,0],[1,0,1,0,2,0,1,0,1],[0,2,1,0,1,0,2,0],[1,0,1,0,1,0,2,0,1,0,1,0,1,0],[0,1,0,2,0,1,0,1,0,2,0],[0,2,1,0,1,0,2,0,1,0],[0,1,0,2,1,0,1,0],[1,0,1],[2,1,0,1,0,2,1,0,1,0,2,1]],[[0],[0,2],[],[2],[0,1,0,1,0,2,0,1,0,1,0],[0,1,0],[0,1,0,1,0,2,0,1,0,1,0],[0,2,1,0,1,0],[1,0,2,1,0,1],[0,1,0,2],[0,2,1,0,1,0,2],[2,1,0,1,0,1,0,2,0,1,0,1],[2,1,0,1,0,2,0,1],[0,1,0,1,0],[2,0,1,0,1,0,2],[2],[0,1,0,1,0],[2,0,1,0,1,0,2],[0,1,0,2,0,1,0,1,0],[0,1,0,2,0,1,0,1,0,2],[2,1,0,1,0,2,0,1,0,1,0,1]],[[0,2,1],[0,1],[2],[],[0,1,0,1],[1,0,1,0,1,0,2,0,1,0,1,0,1],[0,1,0,2,1],[0,2,1,0,1,0,1],[0,1,0,1,0,1,0],[1,0,1,0,1,0,2,0,1,0,1,0,1],[0,2,1,0,1,0,2,1],[0,1,0,2,0,1,0,1,0,1],[2,1,0,1,0,1,0,2,1],[0,2,1,0],[2,0,1,0,2,0],[2],[2,1,0,1,0,1,0,2,1],[0,1,0,1,0,1,0],[2,0,1,0,1,0,2,0,1,0],[2,0,1,0,2,0,1,0,1,0],[0,1,0,2,0,1,0,1,0,2,1]],[[1,0,2,0,1],[0,2,1,0,1],[0,1,0,1,0,2,0,1,0,1,0],[0,1,0,1],[],[0,2,1,0,1,0,1,0],[0,1,0,1,0,2,0,1,0,1,0],[0,1,0,1,0,1],[0,1,0,2,1,0,1],[2,1],[2,1,0,1,0,2,0,1],[0,1,0],[0,2,1,0,1,0,2,1,0,1],[0,1,0,2,1,0,1,0],[0,1,0],[0,1,0,2,1,0,1,0,1,0],[2,0,1,0,2,0],[2,1,0,1,0,2,1,0],[1,0,2,0,1],[0,2,1,0,1,0,2,1,0,1,0,1,0],[0,2,1,0,1,0,2,0,1,0]],[[0,2,1,0],[0,2,0],[0,1,0],[1,0,1,0,1,0,2,0,1,0,1,0,1],[0,2,1,0,1,0,1,0],[],[2,1],[0,1,0,1,0],[1,0,2,0,1,0,1,0,2,0],[1,0,1,0,1,0,2,0,1,0,1,0,1],[2,0,1,0,2,0],[0,2,0],[1,0,1,0,1],[0,1,0,2,1,0],[0,2,1,0,1,0,2,1,0],[0,1,0,2,0,1,0,1,0,1,0],[2,0,1,0,2,1,0,1],[2,1,0,1,0,2,0,1],[1,0,1,0,1],[0,2,1,0,1,0,1,0,2,1,0],[0,1,0,2,0,1,0,1,0,2,1,0]],[[0,1,0,2,0,1],[1,0,1],[0,1,0,1,0,2,0,1,0,1,0],[0,1,0,2,1],[0,1,0,1,0,2,0,1,0,1,0],[2,1],[],[1,0,2,1,0,1],[0,2,1,0,1,0,1,0,2,0,1],[0,2,1,0,1,0,1,0,2],[0,1,0,1,0,2,1],[1,0,2,1,0,1,0,2,1,0,1],[0,1,0,1,0,2,0,1],[2,0,1,0,2],[1,0,1,0,2,0,1,0],[0,1,0,2,1,0,1,0,1,0,2],[0,1,0,2,1,0,1,0],[0,2,1,0],[0,1,0,2,1,0,1,0,1,0,2,1,0,1],[1,0,1],[2,0,1,0,2]],[[0,1,0,2,0,1,0],[1,0,1,0,2,0,1,0,1],[0,2,1,0,1,0],[0,2,1,0,1,0,1],[0,1,0,1,0,1],[0,1,0,1,0],[1,0,2,1,0,1],[],[0,1,0,2,0,1,0],[0,2,1,0],[1],[0,1,0,2,1,0,1,0,1],[2,1,0,1,0,2,1,0],[1,0,1,0,2,0,1,0,1],[2,0,1,0,2,1,0,1],[1],[0,2,1,0,1,0,2,1,0,1,0,1],[0,2,1,0,1,0,2,1,0,1,0],[0,1,0,2,1,0,1,0],[2,0,1,0,2,0],[2,1,0,1,0,2,0,1]],[[0,1,0,2,0,1,0],[0,1,0,2,0,1,0,1],[1,0,2,1,0,1],[0,1,0,1,0,1,0],[0,1,0,2,1,0,1],[1,0,2,0,1,0,1,0,2,0],[0,2,1,0,1,0,1,0,2,0,1],[0,1,0,2,0,1,0],[],[2,1,0,1,0,2,1],[1,0,1,0,1,0,2,0],[0,2,1,0,1,0,1,0,2,0,1,0,1],[0,1,0,1,0,2,1,0,1],[0,1,0,2,1,0,1,0,1,0,2,1,0,1,0],[2,1],[2,1,0,1,0,2,1,0,1,0,2,1],[0,1,0,1,0,2,0,1,0,1],[0,1,0,1,0,1,0],[0,1,0,2,1,0,1,0,1,0,2,0,1],[2,1,0,1,0,2,1],[0,2,1,0]],[[0],[0,1,0,2,0],[0,1,0,2],[1,0,1,0,1,0,2,0,1,0,1,0,1],[2,1],[1,0,1,0,1,0,2,0,1,0,1,0,1],[0,2,1,0,1,0,1,0,2],[0,2,1,0],[2,1,0,1,0,2,1],[],[0,1,0,1,0,2],[0,1,0,2,1,0,1,0,1,0,2,1,0],[1,0,1,0,2,0,1,0],[0,2,1,0,1,0,1,0,2,0],[0,1,0,1,0,2,0],[0,1,0,2,1,0,1,0,1,0,2,1],[1,0,2,1,0,1],[1,0,2,0,1,0,1,0],[0,2,1,0,1,0,2,1,0],[2,1,0,1,0,2,1],[0]],[[1,0,2,0,1,0,1,0,2,0,1],[0,2,0,1,0,1,0,2,0],[0,2,1,0,1,0,2],[0,2,1,0,1,0,2,1],[2,1,0,1,0,2,0,1],[2,0,1,0,2,0],[0,1,0,1,0,2,1],[1],[1,0,1,0,1,0,2,0],[0,1,0,1,0,2],[],[1,0,2,1,0,1],[0,2,0,1,0,1,0,2,0],[1,0,2,0,1,0,1,0],[1,0,2,0,1,0,1,0,2,0,1],[1],[0,2,1,0,1,0,2,1,0,1,0,2],[0,2,1,0,1,0,2,1,0,1,0,2,1],[0,2,1,0],[0,1,0,2,1,0,1,0,2],[0,1,0,2,1,0,1,0,2,1]],[[1,0,1,0,2,1,0,1,0,1],[0,2,0],[2,1,0,1,0,1,0,2,0,1,0,1],[0,1,0,2,0,1,0,1,0,1],[0,1,0],[0,2,0],[1,0,2,1,0,1,0,2,1,0,1],[0,1,0,2,1,0,1,0,1],[0,2,1,0,1,0,1,0,2,0,1,0,1],[0,1,0,2,1,0,1,0,1,0,2,1,0],[1,0,2,1,0,1],[],[2,0,1,0,1,0],[0,1,0,2,1,0,1,0,1,0,2,0],[0,1,0],[0,1,0,1,0,2,1,0,1,0,1,0,2,1],[0,1,0,1,0,2,1,0,1,0,1],[1,0,2,1,0,1,0,2,1,0,1],[0,2,1,0,1,0,2,1,0,1,0,2,1,0],[2,1],[0,1,0,1,0,2,0,1,0,1,0,1]],[[0,2,1,0,1,0,2,0,1],[0,2,0,1,0,1,0,2,0],[2,1,0,1,0,2,0,1],[2,1,0,1,0,1,0,2,1],[0,2,1,0,1,0,2,1,0,1],[1,0,1,0,1],[0,1,0,1,0,2,0,1],[2,1,0,1,0,2,1,0],[0,1,0,1,0,2,1,0,1],[1,0,1,0,2,0,1,0],[0,2,0,1,0,1,0,2,0],[2,0,1,0,1,0],[],[2,1],[0,2,1,0,1,0,2,1,0,1,0,2,1,0],[1,0,1,0,2,1,0,1,0,1],[2,1,0,1,0,1,0,2,1],[0,1,0,2,1,0,1,0,2,0,1],[1,0,1,0,1],[0,1,0,2,1,0,1,0,2,1,0,1],[0,1,0,1,0,2,1,0,1,0,2,1,0]],[[0,1,0,2,0,1,0],[1,0,1,0,2,0,1,0,1],[0,1,0,1,0],[0,2,1,0],[0,1,0,2,1,0,1,0],[0,1,0,2,1,0],[2,0,1,0,2],[1,0,1,0,2,0,1,0,1],[0,1,0,2,1,0,1,0,1,0,2,1,0,1,0],[0,2,1,0,1,0,1,0,2,0],[1,0,2,0,1,0,1,0],[0,1,0,2,1,0,1,0,1,0,2,0],[2,1],[],[0,1,0,1,0,2,1,0],[2,0,1,0,2,1,0,1,0,2],[0,1,0,1,0],[0,1,0,1,0,2,0,1,0],[0,2,1,0,1,0,1,0,2,0,1,0],[1,0,2,1,0,1],[2,0,1,0,2]],[[1,0,2,0,1,0,1,0,2,0,1],[0,2,1,0,1,0,2,0],[2,0,1,0,1,0,2],[2,0,1,0,2,0],[0,1,0],[0,2,1,0,1,0,2,1,0],[1,0,1,0,2,0,1,0],[2,0,1,0,2,1,0,1],[2,1],[0,1,0,1,0,2,0],[1,0,2,0,1,0,1,0,2,0,1],[0,1,0],[0,2,1,0,1,0,2,1,0,1,0,2,1,0],[0,1,0,1,0,2,1,0],[],[0,1,0,2,1,0,1,0],[0,1,0,2,1,0,1,0,2,0],[2,0,1,0,1,0,2],[2,0,1,0,1,0,1,0],[0,2,1,0,1,0,2,1,0,1,0,2,0],[0,1,0,2,1,0,1,0,2,1,0]],[[0,1,0,1,0,2,1,0,1,0,1,0],[1,0,1,0,1,0,2,0,1,0,1,0,1,0],[2],[2],[0,1,0,2,1,0,1,0,1,0],[0,1,0,2,0,1,0,1,0,1,0],[0,1,0,2,1,0,1,0,1,0,2],[1],[2,1,0,1,0,2,1,0,1,0,2,1],[0,1,0,2,1,0,1,0,1,0,2,1],[1],[0,1,0,1,0,2,1,0,1,0,1,0,2,1],[1,0,1,0,2,1,0,1,0,1],[2,0,1,0,2,1,0,1,0,2],[0,1,0,2,1,0,1,0],[],[0,2,1,0],[1,0,1,0,2,0],[0,1,0,1,0,2,1,0,1,0,1,0,2],[0,1,0,1,0,2,1,0,1,0,1,0],[0,1,0,1,0,2,0,1,0,1,0,1,0]],[[1,0,1,0,2,0,1,0,1,0,2,0],[0,1,0,2,0,1,0,1,0,2,0],[0,1,0,1,0],[2,1,0,1,0,1,0,2,1],[2,0,1,0,2,0],[2,0,1,0,2,1,0,1],[0,1,0,2,1,0,1,0],[0,2,1,0,1,0,2,1,0,1,0,1],[0,1,0,1,0,2,0,1,0,1],[1,0,2,1,0,1],[0,2,1,0,1,0,2,1,0,1,0,2],[0,1,0,1,0,2,1,0,1,0,1],[2,1,0,1,0,1,0,2,1],[0,1,0,1,0],[0,1,0,2,1,0,1,0,2,0],[0,2,1,0],[],[0,1,0,2,1,0,1,0,2,1,0,1,0],[0,2,1,0,1,0,2,1,0],[0,1,0,1,0,2,1,0,1,0,2],[1,0,2,1,0,1,0,1,0,2,1,0,1]],[[0,2,1,0,1,0,2,0,1,0],[0,2,1,0,1,0,2,0,1,0],[2,0,1,0,1,0,2],[0,1,0,1,0,1,0],[2,1,0,1,0,2,1,0],[2,1,0,1,0,2,0,1],[0,2,1,0],[0,2,1,0,1,0,2,1,0,1,0],[0,1,0,1,0,1,0],[1,0,2,0,1,0,1,0],[0,2,1,0,1,0,2,1,0,1,0,2,1],[1,0,2,1,0,1,0,2,1,0,1],[0,1,0,2,1,0,1,0,2,0,1],[0,1,0,1,0,2,0,1,0],[2,0,1,0,1,0,2],[1,0,1,0,2,0],[0,1,0,2,1,0,1,0,2,1,0,1,0],[],[0,1,0,1,0,2,1,0,1,0],[0,2,1,0,1,0,1,0,2,1,0],[0,1,0,1,0,2,1,0,1,0,2,1]],[[1,0,2,0,1],[0,1,0,2,1,0,1,0],[0,1,0,2,0,1,0,1,0],[2,0,1,0,1,0,2,0,1,0],[1,0,2,0,1],[1,0,1,0,1],[0,1,0,2,1,0,1,0,1,0,2,1,0,1],[0,1,0,2,1,0,1,0],[0,1,0,2,1,0,1,0,1,0,2,0,1],[0,2,1,0,1,0,2,1,0],[0,2,1,0],[0,2,1,0,1,0,2,1,0,1,0,2,1,0],[1,0,1,0,1],[0,2,1,0,1,0,1,0,2,0,1,0],[2,0,1,0,1,0,1,0],[0,1,0,1,0,2,1,0,1,0,1,0,2],[0,2,1,0,1,0,2,1,0],[0,1,0,1,0,2,1,0,1,0],[],[0,1,0,1,0,2,0,1,0,1,0],[2,1]],[[2,0,1,0,2,1,0,1,0,2],[1,0,1],[0,1,0,2,0,1,0,1,0,2],[2,0,1,0,2,0,1,0,1,0],[0,2,1,0,1,0,2,1,0,1,0,1,0],[0,2,1,0,1,0,1,0,2,1,0],[1,0,1],[2,0,1,0,2,0],[2,1,0,1,0,2,1],[2,1,0,1,0,2,1],[0,1,0,2,1,0,1,0,2],[2,1],[0,1,0,2,1,0,1,0,2,1,0,1],[1,0,2,1,0,1],[0,2,1,0,1,0,2,1,0,1,0,2,0],[0,1,0,1,0,2,1,0,1,0,1,0],[0,1,0,1,0,2,1,0,1,0,2],[0,2,1,0,1,0,1,0,2,1,0],[0,1,0,1,0,2,0,1,0,1,0],[],[0,1,0,2,1,0,1,0,1,0,2,1,0,1,0]],[[0],[2,1,0,1,0,2,1,0,1,0,2,1],[2,1,0,1,0,2,0,1,0,1,0,1],[0,1,0,2,0,1,0,1,0,2,1],[0,2,1,0,1,0,2,0,1,0],[0,1,0,2,0,1,0,1,0,2,1,0],[2,0,1,0,2],[2,1,0,1,0,2,0,1],[0,2,1,0],[0],[0,1,0,2,1,0,1,0,2,1],[0,1,0,1,0,2,0,1,0,1,0,1],[0,1,0,1,0,2,1,0,1,0,2,1,0],[2,0,1,0,2],[0,1,0,2,1,0,1,0,2,1,0],[0,1,0,1,0,2,0,1,0,1,0,1,0],[1,0,2,1,0,1,0,1,0,2,1,0,1],[0,1,0,1,0,2,1,0,1,0,2,1],[2,1],[0,1,0,2,1,0,1,0,1,0,2,1,0,1,0],[]]] : List (List (List (Fin 3))))).getD i []).getD j []

def wordCurve : List (Fin 3) → Fin 21 → Fin 21
  | [], i => i
  | w::l, i => wallCurve w (wordCurve l i)

def wordSign : List (Fin 3) → ℤ
  | [] => 1
  | _::l => -wordSign l

/-- The certificate for a pair. -/
def pairCheck (i j : Fin 21) : Bool :=
  let l := pairWord i j
  let a := wordCurve l i
  let b := wordCurve l j
  if Darts.cosineEntry i j = 0 then
    (i == j) || (a == i && b == j && wordSign l == -1) || (a == j && b == i && wordSign l == 1)
  else (a == 0 && b == 1 && Darts.cosineEntry i j == wordSign l) ||
    (a == 1 && b == 0 && Darts.cosineEntry i j == -wordSign l)

theorem pair_table : ∀ i j, pairCheck i j = true := by decide +kernel

/-- A skew matrix that the walls carry to its negative is a multiple of the crossing matrix. -/
theorem crossing_unique (X : Fin 21 → Fin 21 → ℝ) (skew : ∀ i j, X j i = -X i j)
    (wall : ∀ w i j, X (wallCurve w i) (wallCurve w j) = -X i j) (i j : Fin 21) :
    X i j = X 0 1*(Darts.cosineEntry i j : ℝ) := by
  have word (l : List (Fin 3)) : X (wordCurve l i) (wordCurve l j) = (wordSign l:ℝ)*X i j := by
    induction l with
    | nil => simp [wordCurve,wordSign]
    | cons w l ih => rw [wordCurve,wordCurve,wall,ih,wordSign]; push_cast; ring
  have sq (l : List (Fin 3)) : (wordSign l:ℝ)^2 = 1 := by
    induction l with
    | nil => simp [wordSign]
    | cons w l ih => rw [wordSign]; push_cast; rw [neg_sq,ih]
  have h := pair_table i j
  have k := word (pairWord i j)
  have q := sq (pairWord i j)
  simp only [pairCheck] at h
  split_ifs at h with c
  · rw [c]
    simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
    rcases h with (h|⟨⟨a,b⟩,e⟩)|⟨⟨a,b⟩,e⟩
    · subst h; have := skew i i; push_cast; linarith
    · rw [a,b,e] at k; push_cast at k ⊢; linarith
    · rw [a,b,e,skew] at k; push_cast at k ⊢; linarith
  · simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
    rcases h with ⟨⟨a,b⟩,e⟩|⟨⟨a,b⟩,e⟩
    · rw [a,b] at k; rw [e,k]; linear_combination -X i j*q
    · rw [a,b,skew 0 1] at k; rw [e]; push_cast; linear_combination -(wordSign (pairWord i j):ℝ)*k-X i j*q

/-- The matrices of an even or odd symmetry on the two parts. -/
theorem parts_sign (k : Symmetry.G) (i j : Fin 6) :
    (six false).R k i j = (if (item k).sign then 1 else -1)*(six true).R k i j := by
  rw [twist k i j]; split <;> simp

/-- The symplectic product. -/
def symplectic (x y : SixVector) : ℝ := (∑ j, x j*conj (y j)).im

theorem symplectic_parts (x y : SixVector) : symplectic x y = ∑ j, ((x j).im*(y j).re-(x j).re*(y j).im) := by
  rw [symplectic,Complex.im_sum]
  exact Finset.sum_congr rfl fun j _ => by simp; ring

theorem symplectic_skew (x y : SixVector) : symplectic y x = -symplectic x y := by
  rw [symplectic_parts,symplectic_parts,←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem rows_unit (k : Symmetry.G) (a b : Fin 6) :
    ∑ i, (six true).R k i a*(six true).R k i b = if a = b then 1 else 0 := by
  let R : Matrix (Fin 6) (Fin 6) ℝ := fun i j => (six true).R k i j
  have h : R*R.transpose = 1 := by
    ext i j
    have o : ∑ n, (six true).R k i n*(six true).R k j n = if i = j then 1 else 0 := Rotation.model_rows k i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact o
  have t := congrFun (congrFun (Matrix.mul_eq_one_comm.mp h) a) b
  rw [Matrix.mul_apply,Matrix.one_apply] at t
  exact t

/-- Transposed action on gradients. -/
theorem symplectic_motion (k : Symmetry.G) {x y x' y' : SixVector}
    (hx : ∀ z, Symmetry.dot (realize x) (realize z) = Symmetry.dot (realize x') (realize (pull k z)))
    (hy : ∀ z, Symmetry.dot (realize y) (realize z) = Symmetry.dot (realize y') (realize (pull k z))) :
    symplectic x y = (if (item k).sign then 1 else -1)*symplectic x' y' := by
  have comp {x x' : SixVector} (hx : ∀ z, Symmetry.dot (realize x) (realize z) = Symmetry.dot (realize x') (realize (pull k z)))
      (a : Fin 6) : (x a).re = ∑ j, (six true).R k a j*(x' j).re ∧
        (x a).im = (if (item k).sign then 1 else -1)*∑ j, (six true).R k a j*(x' j).im := by
    have h1 := hx (Pi.single a 1)
    have h2 := hx (Pi.single a Complex.I)
    rw [realize_dot,realize_dot] at h1 h2
    have p (m : Fin 6) : ((Pi.single a 1 : SixVector) m) = if m = a then 1 else 0 := by
      rw [Pi.single_apply]
    have q (m : Fin 6) : ((Pi.single a Complex.I : SixVector) m) = if m = a then Complex.I else 0 := by
      rw [Pi.single_apply]
    simp only [pull,p] at h1
    simp only [pull,q] at h2
    simp [apply_ite Complex.re,apply_ite Complex.im] at h1 h2
    refine ⟨h1.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _),h2.trans ?_⟩
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [parts_sign]; ring
  have key (f h : Fin 6 → ℝ) : ∑ a, (∑ j, (six true).R k a j*f j)*(∑ j, (six true).R k a j*h j) = ∑ j, f j*h j := by
    simp only [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    have e (j : Fin 6) : ∑ a, (six true).R k a i*f i*((six true).R k a j*h j) = f i*h j*(if i = j then 1 else 0) := by
      rw [←rows_unit k i j,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp [e]
  rw [symplectic_parts,symplectic_parts]
  simp only [fun a => (comp hx a).1,fun a => (comp hx a).2,fun a => (comp hy a).1,fun a => (comp hy a).2]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,←key (fun j => (x' j).im) (fun j => (y' j).re),
    ←key (fun j => (x' j).re) (fun j => (y' j).im),mul_sub,Finset.mul_sum,Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · exact Finset.sum_congr rfl fun _ _ => by ring

section Periods
variable {u : UpperUniformization} {L : ℝ} {o : Box.Point} (ref : Box.Reference L o)

/-- Traces related by a turn of the circle have related periods. -/
theorem gradient_turn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {row : Ω → SixVector}
    (hL : 0 < L) {l m : Lift L μ} (a : Frame l row) (b : Frame m row) {σ c : ℝ} (hσ : σ = 1 ∨ σ = -1) (x y : SixVector)
    (e : ∀ t, (b.along (σ*t+c) y).re = (a.along t x).re) :
    Symmetry.dot (realize a.gradient) (realize x) = Symmetry.dot (realize b.gradient) (realize y) := by
  rw [realize_dot,realize_dot,←Frame.variation,←Frame.variation]
  have m : MeasurePreserving (Turn.turn hL σ c hσ) (arc L) (arc L) := Turn.turn_preserving hL _ _ _
  rw [←m.integral_comp (Turn.turn hL σ c hσ).measurableEmbedding (fun s => (b.along s y).re)]
  apply integral_congr_ae
  unfold arc
  rw [←restrict_Ioc_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [←e s]
  obtain ⟨n,hn⟩ := Turn.raw_spec hL σ c s
  have p : Function.Periodic (fun s => (b.along s y).re) L := by
    intro s
    have k := ((b.form y).periodic hL).period _
      (Strip.Holomorphic.line_mem (Strip.Holomorphic.height_lt 0) s)
    have f (s : ℝ) : (b.along s y).re = ((b.form y).flatten (s+Strip.Holomorphic.height 0*Complex.I)).re := by
      rw [Frame.along_form,Quadratic.flatten,←point_flat,Complex.conj_re]
    change (b.along (s+L) y).re = (b.along s y).re
    rw [f,f,←k]
    congr 2; push_cast; ring
  have q := p.int_mul n (σ*s+c)
  change _ = (b.along (Turn.turn hL _ _ _ s) y).re
  rw [Turn.turn_apply _ _ _ _ hs,hn]
  exact q.symm

variable {g : ℝ} (s : ScalarInputs u g)

/-- The gradient of the length of the i-th curve. -/
def curveGradient (i : Fin 21) : SixVector := (coverFrame ref s (curveFrame ref i) (curve_deck ref i)).gradient

/-- The walls change the sign of the products of the length gradients. -/
theorem wall_symplectic (w : Fin 3) (i j : Fin 21) :
    symplectic (curveGradient ref s (wallCurve w i)) (curveGradient ref s (wallCurve w j)) =
      -symplectic (curveGradient ref s i) (curveGradient ref s j) := by
  have h (i : Fin 21) (z : SixVector) : Symmetry.dot (realize (curveGradient ref s i)) (realize z) =
      Symmetry.dot (realize (curveGradient ref s (wallCurve w i))) (realize (pull (wallIndex w) z)) := by
    have o : (if wallFlip w i then (-1:ℝ) else 1) = 1 ∨ (if wallFlip w i then (-1:ℝ) else 1) = -1 := by
      split <;> simp
    refine gradient_turn (c := wallShift w i*(L/8)) (reference_pos ref) _ _ o z _ fun t => ?_
    rw [along_motion ref s (wallIndex w) z i (wallCurve w i) o (wall_motion u ref w i) t]
    cases (item (wallIndex w)).sign <;> simp [direct_value]
  have m := symplectic_motion (wallIndex w) (h i) (h j)
  have odd : (item (wallIndex w)).sign = false := by rw [wallIndex_item]; fin_cases w <;> decide
  rw [m,odd]; simp

/-- Wolpert's formula for all crossings follows from a single one. -/
theorem wolpert_all {c : ℝ} (h : |symplectic (curveGradient ref s 0) (curveGradient ref s 1)| = c) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ i j : Fin 21,
      symplectic (curveGradient ref s i) (curveGradient ref s j) = σ*c*(Darts.cosineEntry i j : ℝ) := by
  have k := crossing_unique (fun i j => symplectic (curveGradient ref s i) (curveGradient ref s j))
    (fun i j => symplectic_skew _ _) (wall_symplectic ref s)
  rcases abs_choice (symplectic (curveGradient ref s 0) (curveGradient ref s 1)) with e|e
  · exact ⟨1,.inl rfl,fun i j => (k i j).trans (by beta_reduce; rw [←h,e]; ring)⟩
  · exact ⟨-1,.inr rfl,fun i j => (k i j).trans (by beta_reduce; rw [←h,e]; ring)⟩
/-- A deformation of the quartic in a direction `seed`. The geometric fields
are constructed. What is assumed: the solutions of the two elliptic equations,
Wolpert's formula at one crossing, whose angle is known, and uniformization of
the deformed metric with its marking. -/
structure QuarticDeformation (t : ℝ) (p : ↥Klein.CuffDomain) where
  seed : SixVector
  small : 0 ≤ t ∧ t ≤ 0.14
  norm : sqSize seed = t^2
  solutions : Solutions ref s seed
  /-- Wolpert's formula for the first two curves, which cross once. -/
  crossing : |symplectic (curveGradient ref s 0) (curveGradient ref s 1)| = |2*triangleAngle L|
  developed : ∀ i : Fin 21, Nonempty (Developed
    (fun z => pulled u (curveFrame ref i) (mixed s seed) z)
    (fun z => solutions.v (coverMap u (curveFrame ref i • z))) L p)

theorem fields_gradient {t : ℝ} {p : ↥Klein.CuffDomain} (d : QuarticDeformation ref s t p) (i : Fin 21) :
    (d.solutions.fields ref s d.small.1 d.small.2 d.norm).gradient i = curveGradient ref s i := by
  rw [FrameFields.gradient_eq _ (Finset.mem_range.mpr i.isLt)]
  have e : (if h : i.val < 21 then (⟨i.val,h⟩ : Fin 21) else 0) = i := by rw [dif_pos i.isLt]
  have a (j : Fin 21) (h : j = i) : (coverFrame ref s (curveFrame ref j) (curve_deck ref j)).gradient =
      (coverFrame ref s (curveFrame ref i) (curve_deck ref i)).gradient := by subst h; rfl
  exact a _ e

theorem QuarticDeformation.develop {t : ℝ} {p : ↥Klein.CuffDomain} (d : QuarticDeformation ref s t p) :
    Nonempty (DevelopedDeformation t L p) := by
  obtain ⟨σ,hσ,W⟩ := wolpert_all ref s rfl
  rw [d.crossing] at W
  obtain ⟨τ,hτ,eτ⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ σ*|2*triangleAngle L| = τ*2*triangleAngle L := by
    rcases abs_choice (2*triangleAngle L) with e|e
    · exact ⟨σ,hσ,by rw [e]; ring⟩
    · exact ⟨-σ,by rcases hσ with h|h <;> simp [h],by rw [e]; ring⟩
  refine ⟨{ fields := d.solutions.fields ref s d.small.1 d.small.2 d.norm
            sign := τ
            orientation := hτ
            wolpert := fun i hi j hj => ?_
            developed := fun i hi => ?_ }⟩
  · have a := fields_gradient ref s d ⟨i,Finset.mem_range.mp hi⟩
    have b := fields_gradient ref s d ⟨j,Finset.mem_range.mp hj⟩
    have k := W ⟨i,Finset.mem_range.mp hi⟩ ⟨j,Finset.mem_range.mp hj⟩
    rw [eτ] at k
    exact ((congrArg₂ symplectic a b).trans k)
  · have k := d.developed ⟨i,Finset.mem_range.mp hi⟩
    have e : (if h : i < 21 then (⟨i,h⟩ : Fin 21) else 0) = ⟨i,Finset.mem_range.mp hi⟩ := dif_pos _
    have hs : (d.solutions.fields ref s d.small.1 d.small.2 d.norm).start = d.seed := start_seed _ _
    have a : (fun z : ℂ => pulled u (curveFrame ref ⟨i,Finset.mem_range.mp hi⟩) (mixed s d.seed) z) =
        (((d.solutions.fields ref s d.small.1 d.small.2 d.norm).frames i hi).form
          (d.solutions.fields ref s d.small.1 d.small.2 d.norm).start).φ := by
      rw [hs]
      funext z
      change _ = ∑ j, pulled u (curveFrame ref (if h : i < 21 then ⟨i,h⟩ else 0)) (coef s j) z*d.seed j
      rw [e]
      change form u (fun i => ∑ j, d.seed j*coef s j i) _*_ = _
      rw [←form_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [pulled]; ring
    rw [←a]
    have b : (fun z : ℍ => d.solutions.v (coverMap u (curveFrame ref ⟨i,Finset.mem_range.mp hi⟩ • z))) =
        fun z => (d.solutions.fields ref s d.small.1 d.small.2 d.norm).v
          (((d.solutions.fields ref s d.small.1 d.small.2 d.norm).lifts i).proj z) := by
      funext z
      change _ = d.solutions.v (coverMap u (curveFrame ref (if h : i < 21 then ⟨i,h⟩ else 0) • z))
      rw [e]
    rwa [←b]
end Periods

#print axioms crossing_unique
#print axioms symplectic_motion
#print axioms wolpert_all
#print axioms QuarticDeformation.develop
end
end Klein.Core.Cylinder
