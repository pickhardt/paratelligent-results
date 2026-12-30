import PeriodGraphMatrix
import PeriodHodgeSplit

/-! Pack the transported graph in the symmetric period space used in
the two contraction arguments. The only data about the basis required
here are that its columns are harmonic, orthonormal, and cup-dual to
the given holomorphic basis. -/
namespace Bolza.PC
noncomputable section
set_option maxHeartbeats 1400000

variable {H U V Y W : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [AddCommGroup W] [Module ℝ W]

structure Frame (d : PeriodHodge H U V Y W) where
  embed : Pair → V
  harmonic : ∀ z, embed z ∈ d.K
  unitary : ∀ z, ‖embed z‖^2 = ‖z 0‖^2 + ‖z 1‖^2
  dual : ∀ i z, d.cup (d.eta i) (embed z) = z i

namespace Frame
variable {d : PeriodHodge H U V Y W} (f : Frame d)

def target (C : ℕ → ℕ → ℂ) (S : ℝ) (u : Pair) : Y :=
  d.pack fun j => f.embed (fun i => matrix C S u i j)

variable {C : ℕ → ℕ → ℂ} {S : ℝ} {u : Pair}

theorem target_col (hc : Enclosed C) (hs : 1.42812 ≤ S)
    (hi : Isotropic (top C) (bottom C S u)) (j : Fin 2) :
    d.col j (f.target C S u) = f.embed (fun i => matrix C S u i j) := by
  apply d.coords (fun k => f.embed (fun i => matrix C S u i k)) (fun _ => f.harmonic _)
  intro a b
  rw [f.dual,f.dual]
  exact matrix_symmetric hc hs hi a b

theorem target_entry (hc : Enclosed C) (hs : 1.42812 ≤ S)
    (hi : Isotropic (top C) (bottom C S u)) (i j : Fin 2) :
    d.cup (d.eta i) (d.col j (f.target C S u)) = matrix C S u i j := by
  rw [f.target_col hc hs hi, f.dual]

theorem target_bound (hc : Enclosed C) (hs : 1.42812 ≤ S)
    (hu : ∀ i, ‖u i‖ = 1) (hi : Isotropic (top C) (bottom C S u)) :
    ‖f.target C S u‖^2 ≤ graphTarget := by
  rw [d.frob, f.target_col hc hs hi, f.target_col hc hs hi, f.unitary,f.unitary]
  exact matrix_bound hc hs hu

#print axioms target_bound
end Frame
end
end Bolza.PC
