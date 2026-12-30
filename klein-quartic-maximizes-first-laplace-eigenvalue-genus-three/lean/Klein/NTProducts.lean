import NTEnergy
/-! The two off-diagonal coordinate pairings give the stress matrix.
The physical normal and tangent use the same disk scale. -/
namespace Klein.Stability
open MeasureTheory Real Finset Filter Topology Column Tiles Tiles.Atlas
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

namespace Glass
open Gallery
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B] {μ : Measure S} {ν : Measure B}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : Calculus H} {g : ℝ} {model : Model μ ν c g}

attribute [local instance] TraceBanks.normed TraceBanks.inner

def weighted (D E : Readout) (n m : Bool) (i j b : ℕ) (y : ℝ) :=
  jac b y • ((gauge b y * D b n i y) * conj (gauge b y * E b m j y))

structure Isometry (d : Charts model) (t : TraceBanks c) : Prop where
  integrable : ∀ w z n m, ∀ i < 8, ∀ j < 8, ∀ b ∈ range 36,
    IntervalIntegrable (weighted (d.read w) (d.read z) n m i j b) volume (-1:ℝ) 1
  pairing : ∀ w z n m, ∀ i < 8, ∀ j < 8,
    ⟪t.coord m j (t.restriction z),t.coord n i (t.restriction w)⟫_ℂ =
    ∑ b ∈ range 36, ∫ y in (-1:ℝ)..1, weighted (d.read w) (d.read z) n m i j b y

namespace Isometry
variable {d : Charts model} {t : TraceBanks c} (a : Isometry d t)

theorem point (D : Readout) (i j b : ℕ) (hb : b ∈ range 36) (y : ℝ) (hy : |y| ≤ 1) :
    weighted D D false true i j b y + weighted D D true false i j b y =
      sideValue D i j b y/2 := by
  have h := physical b hb y hy
  simp only [weighted,Complex.real_smul,map_mul,Complex.conj_ofReal,sideValue]
  linear_combination (D b false i y * conj (D b true j y) + D b true i y * conj (D b false j y))*h

include a in
theorem stress (w : H) (i : ℕ) (hi : i < 8) (j : ℕ) (hj : j < 8) :
    t.mirror.matrix w i j = ∑ b ∈ range 36, contribution (d.read w) i j b := by
  change ⟪t.coord true j (t.restriction w),t.coord false i (t.restriction w)⟫_ℂ +
    ⟪t.coord false j (t.restriction w),t.coord true i (t.restriction w)⟫_ℂ = _
  rw [a.pairing w w false true i hi j hj,a.pairing w w true false i hi j hj,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro b hb
  rw [← intervalIntegral.integral_add (a.integrable w w false true i hi j hj b hb)
    (a.integrable w w true false i hi j hj b hb),contribution,← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  exact fun y hy => point _ i j b hb y (abs_le.mpr hy)

#print axioms stress
end Isometry
end Glass
end
end Klein.Stability

