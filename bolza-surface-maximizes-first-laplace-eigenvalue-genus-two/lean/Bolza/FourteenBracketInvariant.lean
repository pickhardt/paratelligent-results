import FourteenBracketRiccati

/-! Connection terms cancel pairwise in the two alternating binomial sums.
No pointwise normalization of the coordinate is required. -/
namespace Bolza.Bracket
noncomputable section
open Filter Topology
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000

variable (p : Quintic) (L : ℂ → ℂ) {x : ℂ}

def raw (j : ℕ) (x : ℂ) :=
  ∑ r ∈ Finset.range (j+1), (-1:ℂ)^r * (Nat.choose (j+1) r:ℂ) *
    (Nat.choose (j+1) (j-r):ℂ) * ordinary p L (fun _ => 1) r x * ordinary p L id (j-r) x

theorem ord_zero (f : ℂ → ℂ) (x : ℂ) : ordinary p L f 0 x = jet p f 0 x := by
  rw [ordinary,jet]

theorem invariant_three (h : Riccati p L x) : raw p L 3 x = numerator p 3 x := by
  have hc : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) x := analyticAt_const
  have hi : AnalyticAt ℂ id x := analyticAt_id
  norm_num [raw,numerator,Finset.sum_range_succ,Nat.choose,a,b,
    ord_zero,ord_one,ord_two p L _ hc h,ord_two p L _ hi h,
    ord_three p L _ hc h,ord_three p L _ hi h]
  ring

theorem invariant_five (h : Riccati p L x) : raw p L 5 x = numerator p 5 x := by
  have hc : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) x := analyticAt_const
  have hi : AnalyticAt ℂ id x := analyticAt_id
  norm_num [raw,numerator,Finset.sum_range_succ,Nat.choose,a,b,
    ord_zero,ord_one,ord_two p L _ hc h,ord_two p L _ hi h,
    ord_three p L _ hc h,ord_three p L _ hi h,
    ord_four p L _ hc h,ord_four p L _ hi h,
    ord_five p L _ hc h,ord_five p L _ hi h]
  ring

/-- Local form of the Schwarzian equation multiplied by P². -/
def Schwarzian (Γ : ℂ → ℂ) (x : ℂ) : Prop := ∀ᶠ z in 𝓝 x,
  DifferentiableAt ℂ Γ z ∧ p.eval z ^ 2 * (deriv Γ z - Γ z ^ 2 / 2) = kernel p z

def scaled (Γ : ℂ → ℂ) (z : ℂ) := p.eval z * Γ z

theorem riccati_of_schwarzian (Γ : ℂ → ℂ) (h : Schwarzian p Γ x) :
    Riccati p (scaled p Γ) x := by
  filter_upwards [h] with z hz
  have D : HasDerivAt (scaled p Γ) (p1 p z * Γ z + p.eval z * deriv Γ z) z :=
    (dp p z).mul hz.1.hasDerivAt
  refine ⟨D.differentiableAt, ?_⟩
  rw [D.deriv, ← hz.2]
  unfold scaled
  ring

#print axioms invariant_three
#print axioms invariant_five
#print axioms riccati_of_schwarzian
end
end Bolza.Bracket
