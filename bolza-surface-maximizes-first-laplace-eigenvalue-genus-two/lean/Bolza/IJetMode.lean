import IJetAdjoint
import ISpectralProjection
import IJetOrtho
import HFour

/-! # Spectral crossing from scalar eigenfunctions

Each scalar eigenvector forms a block of size one. Repeated eigenvalues
therefore retain their full multiplicity. -/
namespace Bolza.Crossing.Moment
open MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3300000
set_option maxRecDepth 17000
variable {Y : Geo.Quintic} {μ : Measure Y.Curve}
    (P : JetPair μ) {A : Ladder μ} (jet : ∀ a, A.Generated (V P a))

theorem entry_block (a b c d : Fin 2) (w : Y.Curve → ℝ) :
    (Ladder.entry μ (P.u a 0 * star (P.u c 0)) (P.u d 0 * star (P.u b 0)) (fun x => (w x : ℂ))).re =
    blockPair (block P w) a b c d := by
  have e : dot μ (P.u a 0 * star (P.u c 0)) (fun x => (w x : ℂ)) = block P w a c := by
    simp [dot,block,Complex.star_def]
  have q : dot μ (fun x => (w x : ℂ)) (P.u d 0 * star (P.u b 0)) = block P w b d := by
    unfold dot block
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.mul_apply,Pi.star_apply,star_mul',star_star]
    ring
  rw [Ladder.entry,e,q,blockPair]

theorem entry_unit (a b c d : Fin 2)
    (orth : ∀ i j, dot μ (P.u i 0) (P.u j 0) = if i = j then 1 else 0) :
    (Ladder.entry μ (P.u a 0 * star (P.u c 0)) (P.u d 0 * star (P.u b 0)) 1).re =
      constantPair a b c d := by
  have e (i j : Fin 2) : dot μ (P.u i 0 * star (P.u j 0)) 1 = if i = j then 1 else 0 := by
    rw [← orth]
    simp [dot]
  rw [Ladder.entry,e,dot_flip μ 1,e,constantPair]
  by_cases h : a = c <;> by_cases k : b = d <;> simp [h,k,eq_comm]

variable [IsFiniteMeasure μ] {gap : ℝ} (s : A.Spectrum gap)
  (hw : ∀ n x, P.w n x = 1) (iso : Stereo.IsometricPair P)
include jet s hw iso in
theorem crossing (i : ℕ) (a b c d : Fin 2) :
    HasSum (fun k => F i (s.σ k) * blockPair (block P (s.ψ k)) a b c d)
      (bracketPair P i a b c d - constantPair a b c d * F i 0) := by
  have v := A.jet_bounded P jet
  have e := s.project (A.smooth_product P jet a c) (A.smooth_product P jet d b)
    (A.adjoint_table P jet a b c d) (fun n => (A.diag_tower P jet a b c d n).symm) i
  rw [entry_unit P a b c d (dot_jet iso v)] at e
  rw [recover P v hw]
  apply e.congr_fun
  intro k
  rw [← entry_block]
  rfl

def fourPoint : FourPoint P gap where
  σ := s.σ
  mult _ := 1
  ψ k _ := s.ψ k
  first := s.first
  sorted := s.sorted
  unbounded := s.unbounded
  spectral i _ a b c d := by
    simpa only [Fin.sum_univ_one] using
      (crossing P jet s hw iso i a b c d).tendsto_sum_nat

#print axioms crossing
#print axioms fourPoint
end
end Bolza.Crossing.Moment
