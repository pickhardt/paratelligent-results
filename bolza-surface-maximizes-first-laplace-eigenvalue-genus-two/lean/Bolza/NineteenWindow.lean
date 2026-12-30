import EighteenModes

/-! # Counting positive spectral windows in the full space

The zero mode is kept in Parseval and omitted from the finite projection.
A window [c-r,c+r] with c ≥ r is far enough from zero for the same
residual bound to control the missing coordinate. In particular no mean
calculation is required of the quasimodes.
-/
namespace Bolza.Quasi
open Finset MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 4300000
set_option maxRecDepth 12000

def withZero (lam : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => lam k

variable {d : ℕ} {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]

private theorem fullParseval (b : Spectrum H) (v : H) :
    HasSum (fun i => ⟪b.fn i,v⟫_ℝ ^ 2) (‖v‖^2) := by
  have p := (b.complete v).mapL (innerSL ℝ v)
  convert p using 1
  · ext i
    simp only [Function.comp_apply,innerSL_apply,real_inner_smul_right]
    rw [real_inner_comm v (b.fn i),sq]
  · rw [innerSL_apply, real_inner_self_eq_norm_sq]

/-- If each individual glued component has a sufficiently small
spectral defect then the spectral window contains at least d eigenvalues.
The evidence that R is the shifted Laplacian of f is its weak pairing
against each eigenfunction. -/
theorem countPositive {lam : ℕ → ℝ} {c r N B δ : ℝ} {f R : Fin d → H} {p : Fin d → K}
    (j : H →ₗᵢ[ℝ] K) (b : Spectrum H)
    (weak : ∀ i k, ⟪b.fn k, R i⟫_ℝ = (withZero lam k - c)*⟪b.fn k, f i⟫_ℝ)
    (g : RawGram p N) (pos : 0 ≤ N) (diff : ∀ i, ‖j (f i) - p i‖ ≤ B)
    (res : ∀ i, ‖R i‖ ≤ δ) (n : 0 ≤ B) (m : 0 ≤ δ) (small : d ≤ 4)
    (zero : r ≤ c) (budget : Budget lam) (u : c+r ≤ 8.24956) (pr : 0 ≤ r)
    (accuracy : 2*δ < r*(N-2*B)) :
    ∃ t : Finset ℕ, t.card = d ∧ ∀ i ∈ t, |lam i - c| ≤ r := by
  classical
  let s := (windowFinite budget u).toFinset
  have member (i : ℕ) : i ∈ s ↔ |lam i-c| ≤ r := Set.Finite.mem_toFinset _
  let A : (Fin d → ℝ) →ₗ[ℝ] ↥s → ℝ :=
    { toFun := fun x i => ⟪b.fn (i.val+1),combine f x⟫_ℝ
      map_add' := by intros; ext; simp [inner_add_right]
      map_smul' := by intros; ext; simp [real_inner_smul_right] }
  have inj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x e
    by_contra ne
    have lower : r^2 * ‖combine f x‖^2 ≤ ‖combine R x‖^2 := by
      apply hasSum_le _ ((fullParseval b (combine f x)).mul_left (r^2)) (fullParseval b (combine R x))
      intro i
      have hR : ⟪b.fn i, combine R x⟫_ℝ =
          (withZero lam i-c)*⟪b.fn i, combine f x⟫_ℝ := by
        simp only [combine_apply, inner_sum, real_inner_smul_right,weak, mul_sum]
        exact sum_congr rfl (fun _ _ => by ring)
      rw [hR,mul_pow]
      by_cases l : r ≤ |withZero lam i-c|
      · have a : r^2 ≤ (withZero lam i-c)^2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ pr l 2
        exact mul_le_mul_of_nonneg_right a (sq_nonneg _)
      cases i with
      | zero =>
        exfalso
        apply l
        simpa [withZero] using zero.trans (le_abs_self c)
      | succ k =>
        have h : k ∈ s := (member k).mpr (lt_of_not_ge l).le
        have z : ⟪b.fn (k+1),combine f x⟫_ℝ = 0 := congrFun e (⟨k,h⟩ : ↥s)
        rw [z]
        simp
    have hi := (combine_error R res m small x).trans_lt
      (mul_lt_mul_of_pos_right accuracy (size_pos ne))
    have lo := mul_le_mul_of_nonneg_left (combine_lower j g pos diff n small x) pr
    have strict : ‖combine R x‖ < r * ‖combine f x‖ := by linarith only [hi,lo]
    exact (not_lt.mpr lower) (by rw [← mul_pow]; exact pow_lt_pow_left₀ strict (norm_nonneg _) (by decide))
  have rank := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Module.finrank_pi,Fintype.card_fin,Fintype.card_coe] at rank
  obtain ⟨t,sub,card⟩ := Finset.exists_subset_card_eq rank
  exact ⟨t,card,fun i hi => (member i).mp (sub hi)⟩

private theorem whole_mass_bound {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (area : μ.real Set.univ = 4 * Real.pi) (v : Lp ℝ 2 μ) {B : ℝ} (pos : 0 ≤ B)
    (bound : ∀ᵐ x ∂μ, |v x| ≤ B) : ‖v‖ ≤ 3.6 * B := by
  have h : ‖v‖^2 ≤ (3.6*B)^2 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    calc
      _ ≤ ∫ _x : X, B^2 ∂μ := by
        apply integral_mono_ae (L2.integrable_inner v v) (integrable_const _)
        filter_upwards [bound] with x hx
        rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hx _
      _ ≤ _ := by
        rw [integral_const,smul_eq_mul,area,mul_pow]
        exact mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_d4]) (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h

attribute [local instance] Model.meas Model.finite Model.normed Model.ips
variable {m : Model} {lam : ℕ → ℝ} {t : Radial.Family} {c D G : ℝ}
theorem Field.positive_window (a : Field m (withZero lam) t d c D G) {N n r : ℝ}
    (gram : RawGram a.p N) (component : n ≤ N) (nonneg : 0 ≤ n)
    (dim : d ≤ 4) (zero : r ≤ c) (budget : Budget lam) (u : c+r ≤ 8.24956) (pr : 0 ≤ r)
    (accuracy : 2*(3.6*cost D G) < r*(n-2*(3.6*|D|))) :
    ∃ s : Finset ℕ, s.card = d ∧ ∀ i ∈ s, |lam i - c| ≤ r := by
  have nn : 0 ≤ cost D G := by unfold cost; positivity
  refine countPositive m.j m.basis a.weak gram (nonneg.trans component)
    (B:=3.6*|D|) (δ:=3.6*cost D G) ?_ ?_ (by positivity) (by positivity) dim zero budget u pr ?_
  · intro i
    apply whole_mass_bound m.area _ (abs_nonneg D)
    filter_upwards [a.chart i,Lp.coeFn_sub (m.j (a.f i)) (a.p i)] with z hz e
    rw [e,Pi.sub_apply]
    exact hz.some.error
  · intro i
    rw [← m.j.norm_map]
    apply whole_mass_bound m.area _ nn
    filter_upwards [a.chart i] with z hz
    exact hz.some.residual
  · exact accuracy.trans_le (mul_le_mul_of_nonneg_left
      (sub_le_sub component le_rfl) pr)


#print axioms countPositive
#print axioms Field.positive_window
end
end Bolza.Quasi
