import MBGram
import NPIsometry
/-! For two equivariant systems of scalar fields, the invariant
real L² pairing obeys the same Schur orthogonality as the trial matrix.
A single unit vector in each system fixes all 144 pairings. -/
namespace Klein.Stability.Tiles.Triangulation
open Finset MeasureTheory ComplexTest Symmetry
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5100000
set_option maxRecDepth 25000

variable {S B : Type} [TopologicalSpace S] [CompactSpace S] [MeasurableSpace S]
  [BorelSpace S] [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ} (a : Triangulation H μ ν g) (σ : Slides)
  {T : Table} {s t : Bool} {v w : SixIndex → S → ℂ}

theorem two_fields (cv : ∀ i, Continuous (v i)) (cw : ∀ j, Continuous (w j))
    (x y : SixIndex → ℝ) :
    productL μ (synth v x) (synth w y) =
      ∑ i, ∑ j, x i*y j*productL μ (v i) (w j) := by
  rw [productL.expand cv (synth_cont cw y)]
  apply sum_congr rfl
  intro i _
  rw [productL.commute,productL.expand cw (cv i),mul_sum]
  apply sum_congr rfl
  intro j _
  rw [productL.commute (w j),mul_assoc]

theorem averageL (r : Six T s) (p : Six T t)
    (cv : ∀ i, Continuous (v i)) (cw : ∀ j, Continuous (w j))
    (hv : ∀ k i x, synth v (r.R k i) (a.move σ k x) = v i x)
    (hw : ∀ k i x, synth w (p.R k i) (a.move σ k x) = w i x) (i j : SixIndex) :
    336 * productL μ (v i) (w j) =
      ∑ m, ∑ n, (∑ k, r.R k i m*p.R k j n) * productL μ (v m) (w n) := by
  have e (k : Symmetry.G) :
      productL μ (synth v (r.R k i)) (synth w (p.R k j)) = productL μ (v i) (w j) := by
    unfold productL
    rw [← (a.iso σ k).integral_comp' (fun x => ⟪synth v (r.R k i) x, synth w (p.R k j) x⟫)]
    simp only [hv,hw]
  calc
    _ = ∑ k, productL μ (synth v (r.R k i)) (synth w (p.R k j)) := by
      simp only [e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      norm_num
    _ = _ := by
      simp only [two_fields cv cw]
      rw [sum_comm]
      apply sum_congr rfl
      intro m _
      rw [sum_comm]
      apply sum_congr rfl
      intro n _
      rw [sum_mul]

theorem gram (r : Six T s) (cv : ∀ i, Continuous (v i))
    (hv : ∀ k i x, synth v (r.R k i) (a.move σ k x) = v i x)
    (unit : productL μ (v 0) (v 0) = 1) (i j : SixIndex) :
    productL μ (v i) (v j) = if i=j then 1 else 0 := by
  have e (k l : SixIndex) :
      336 * productL μ (v k) (v l) =
        56 * delta k l * (∑ m, productL μ (v m) (v m)) := by
    rw [a.averageL σ r r cv cv hv hv,mul_sum]
    apply sum_congr rfl
    intro m _
    simp [same,delta]
  have z := e 0 0
  simp only [unit,delta,if_true,mul_one] at z
  have p := e i j
  by_cases eq : i=j <;> simp only [delta,eq,if_true,if_false,mul_one,mul_zero,zero_mul] at p ⊢ <;>
    linarith only [p,z]

theorem orthogonal (r : Six T true) (p : Six T false)
    (cv : ∀ i, Continuous (v i)) (cw : ∀ j, Continuous (w j))
    (hv : ∀ k i x, synth v (r.R k i) (a.move σ k x) = v i x)
    (hw : ∀ k i x, synth w (p.R k i) (a.move σ k x) = w i x) (i j : SixIndex) :
    productL μ (v i) (w j) = 0 := by
  have z := a.averageL σ r p cv cw hv hw i j
  simp only [opposite,zero_mul,sum_const_zero] at z
  linarith only [z]

#print axioms gram
#print axioms orthogonal
end
end Klein.Stability.Tiles.Triangulation
