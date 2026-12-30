import NPJet
import JVariation
/-! The variation matrix is the integral against projected derivatives.
Pad the 8 by 8 block by zeros for the older array representation. -/
namespace Klein.Stability
open MeasureTheory Real Finset
open scoped RealInnerProductSpace ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B]
  {μ : Measure S} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {g : ℝ}

namespace Tiles.Triangulation
open Atlas
variable (a : Triangulation H μ ν g)

open ComplexTest
variable [TopologicalSpace S] {σ : Slides}

open ComplexColumn
variable {T : Symmetry.Table} {s : Bool}

def point (i j : I) (x : S) := linearEntry
  (a.eval.dx a.projected x i) (a.eval.dy a.projected x i)
  (a.eval.dx a.projected x j) (a.eval.dy a.projected x j)
def variation (m : S → ℂ) (i j : ℕ) :=
  if h : i < 8 ∧ j < 8 then ∫ x, a.point ⟨i,h.1⟩ ⟨j,h.2⟩ x (m x) ∂μ else (0:ℂ)
omit [TopologicalSpace S] in
theorem entry (m : S → ℂ) (i j : I) :
    a.variation m i.val j.val = ∫ x, a.point i j x (m x) ∂μ := dif_pos ⟨i.isLt,j.isLt⟩

omit [TopologicalSpace S] in
theorem wirtinger_entry (m : S → ℂ) (i j : I) :
    a.variation m i.val j.val = ∫ x, wirtinger (m x) (a.eval.dx a.projected x i)
      (a.eval.dy a.projected x i) (a.eval.dx a.projected x j) (a.eval.dy a.projected x j) ∂μ := by
  rw [a.entry]
  exact integral_congr_ae (Filter.Eventually.of_forall (fun _ => polar_eq _ _ _ _ _))

variable {a} (d : FrameLaws a σ)
include d
variable [CompactSpace S] [BorelSpace S]

theorem FrameLaws.integrable {m : S → ℂ} (cm : Continuous m) (i j : I) :
    Integrable (fun x => a.point i j x (m x)) μ := by
  have dx : Continuous (a.eval.dx a.projected) := d.vectors.measured d.regular false
  have dy : Continuous (a.eval.dy a.projected) := d.vectors.measured d.regular true
  change Integrable (fun x => ComplexTest.polar (m x) (a.eval.dx a.projected x i) (a.eval.dy a.projected x i)
    (a.eval.dx a.projected x j) (a.eval.dy a.projected x j)) μ
  have c₁ := Complex.continuous_conj.comp (by fun_prop : Continuous (fun x => a.eval.dx a.projected x j))
  have c₂ := Complex.continuous_conj.comp (by fun_prop : Continuous (fun x => a.eval.dy a.projected x j))
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  unfold ComplexTest.polar
  fun_prop

theorem FrameLaws.mixed {v : SixIndex → S → ℂ} (cv : ∀ i, Continuous (v i)) (z : SixIndex → ℝ) :
    mix (fun l => a.variation (v l)) z = a.variation (synth v z) := by
  funext i j
  rw [mix_eval]
  by_cases h : i < 8 ∧ j < 8
  · let r : I := ⟨i,h.1⟩
    let t : I := ⟨j,h.2⟩
    have int (k : SixIndex) (_ : k ∈ univ) :
        Integrable (fun x => z k • a.point r t x (v k x)) μ :=
      (d.integrable (cv k) r t).smul _
    simp only [variation,dif_pos h,synth,map_sum,map_smul]
    rw [integral_finset_sum _ int]
    apply sum_congr rfl
    intro k _
    rw [integral_smul,Complex.real_smul]
  · simp [variation,h]

#print axioms FrameLaws.mixed
end Tiles.Triangulation
end
end Klein.Stability
