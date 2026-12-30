import FourteenBridge
import FourteenSlope
import Thermal

/-! A sharper quasimode window bounds how much the eigenvalue can
have dropped. Feeding this fact back into the trial inequality twice
shrinks the permitted deformation, without changing the trial spaces. -/
namespace Bolza.Geo
open PeriodSym.Curve PC
noncomputable section
attribute [local instance] SheetArea.pointSpace
set_option maxHeartbeats 5100000
set_option maxRecDepth 14000

theorem ceiling {L : ℝ} (Q : ThermalQuasimodes L) (first : ∀ i, L ≤ Q.lam i) :
    L ≤ 3.838887690 := by
  obtain ⟨a,ca,ma⟩ := Q.T.window (r:=0.000000431) Q.budget
    (by norm_num [center]) (by norm_num) (by norm_num [glueError,abs_div])
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < a.card by omega)
  have win := (abs_le.mp (ma i hi)).2
  unfold center at win
  linarith only [first i,win]

variable {ρ : Point → ℝ} (m : HyperbolicData ρ) {gap : Moduli → ℝ}

def NearConclusion (gap : Moduli → ℝ) (x : Moduli) : Prop :=
  ∃ h : m.density.product.Q, ‖h‖ < 0.003947 ∧
    (∀ p, ‖m.density.product.quadratic.bel h p‖ < 0.00217085) ∧
    (∃ q : Quintic, ∃ φ : Quintic.base.Curve ≃ₜ q.Curve,
      Realizes ρ (m.density.product.quadratic.bel h) q φ ∧ q.moduli = x) ∧
    gap x - gap Quintic.base.moduli ≤ -0.10851*‖h‖^2 ∧
    ‖h‖ ≤ Real.sqrt ((gap Quintic.base.moduli - gap x)/0.10851)

theorem feedback (x : Moduli) (high : 3.838886 ≤ gap x)
    (Q : ThermalQuasimodes (gap Quintic.base.moduli)) (first : ∀ i, gap Quintic.base.moduli ≤ Q.lam i)
    (c : TrialCoefficients (gap Quintic.base.moduli))
    (trials : ∀ r, Deformed m.density x r → 0 < r → r ≤ 0.04 → TrialData c (gap x) r)
    (zero : Deformed m.density x 0 → x = Quintic.base.moduli)
    {r : ℝ} (rep : Deformed m.density x r) (size : r < 0.032845) :
    NearConclusion m gap x := by
  have upper := ceiling Q first
  have lower := Q.enclosure
  unfold center at lower
  have inequality : r < 0.003947 ∧ gap x - gap Quintic.base.moduli ≤ -0.10851*r^2 := by
    have hr : 0 ≤ r := by
      obtain ⟨h,e,_⟩ := rep
      exact e ▸ norm_nonneg h
    rcases hr.eq_or_lt with e|pos
    · have eq := zero (e.symm ▸ rep)
      rw [← e,eq]
      norm_num
    · have small : r ≤ 0.04 := by linarith only [size]
      have data := (trials r rep pos small).rayleigh pos small
        (by linarith only [lower]) (by linarith only [upper])
      exact TrialSlope.narrow data hr size.le (by linarith only [high,upper])
  obtain ⟨h,rfl,_,geo⟩ := rep
  refine ⟨h,inequality.1,?_,geo,inequality.2,?_⟩
  · intro p
    have bd := (m.disks.model m.density.product).pointwise m.density.product.quadratic.hnorm h p
    exact lt_of_le_of_lt bd (by linarith only [inequality.1])
  · apply Real.le_sqrt_of_sq_le
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 0.10851)).mpr
    linarith only [inequality.2]

#print axioms ceiling
#print axioms feedback
end
end Bolza.Geo
