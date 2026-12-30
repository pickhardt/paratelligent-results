import NextCot
import NextPhase
import NextPaths

/-! # The usual matrix normalization of the octagon

We use equation (5) of Ebbens, Iordanov, Teillaud and Vegter,
"Delaunay triangulations of generalized Bolza surfaces", arXiv:2103.05960,
with g = 2. The paper numbers the sides counterclockwise. The disk words
in this project number them clockwise, hence the index negation. -/
namespace Bolza.Quasi.Mirrors.Oct
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000

def diagonal : ℝ := Real.cos (Real.pi/8) / Real.sin (Real.pi/8)

def entry (j : Fin 8) : ℂ :=
  Complex.exp (((j.val : ℂ) * (Real.pi : ℂ) / 4) * Complex.I) *
    (Real.sqrt (diagonal^2-1) : ℂ)

def pairing (j : Fin 8) (z : ℂ) :=
  ((diagonal:ℂ)*z + entry j) / (star (entry j)*z + (diagonal:ℂ))

def product : List (Fin 8) → ℂ → ℂ
  | [],z => z
  | j :: js,z => pairing j (product js z)

def Presentation {X : Type} (f : ℂ → X) : Prop :=
  ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 →
    (f z = f w ↔ ∃ l : List (Fin 8), product l z = w)

theorem entry_eq (j : Fin 8) : entry j = (diagonal:ℂ)*dir (-j) := by
  rw [entry,phase,diagonal,cot_eighth,factor,Complex.ofReal_mul]
  ring

theorem pairing_eq (j : Fin 8) (z : ℂ) : pairing j z = move (-j) z := by
  have ne : (diagonal:ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero,diagonal,cot_eighth]
    unfold root
    positivity
  have real : star (diagonal:ℂ) = (diagonal:ℂ) := Complex.conj_ofReal _
  rw [pairing,entry_eq,star_mul',real,← mul_add,
    show (diagonal:ℂ) * star (dir (-j)) * z + diagonal =
      (diagonal:ℂ)*(1+star (dir (-j))*z) by ring,mul_div_mul_left _ _ ne]
  rfl

theorem product_eq (l : List (Fin 8)) (z : ℂ) :
    product l z = path (l.map Neg.neg) z := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [product,ih,pairing_eq,List.map_cons,path]

theorem presentation_iff {X : Type} {f : ℂ → X} : Presentation f ↔ Octagon f := by
  have orbit (z w : ℂ) (hz : ‖z‖ < 1) :
      (∃ l, product l z = w) ↔ Relation.EqvGen Step z w := by
    rw [word_iff hz]
    constructor
    · rintro ⟨l,h⟩
      exact ⟨_,(product_eq l z).symm.trans h⟩
    · rintro ⟨l,h⟩
      refine ⟨l.map Neg.neg,?_⟩
      rw [product_eq,List.map_map]
      simpa [Function.comp_def] using h
  constructor
  · intro h z w hz hw
    exact (h z w hz hw).trans (orbit z w hz)
  · intro h z w hz hw
    exact (h z w hz hw).trans (orbit z w hz).symm

#print axioms pairing_eq
#print axioms presentation_iff
end
end Bolza.Quasi.Mirrors.Oct
