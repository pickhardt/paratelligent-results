import NineteenCluster
import EighteenModesGram

/-! # The raw columns detect every eigenvector in a saturated window

Delete the chosen coordinate from the window. A nontrivial combination of
the glued columns vanishes on what remains, by dimension. If the deleted
coordinate also vanished on all raw columns, the gluing error would control
it, while the residual would control the entire complement. This contradicts
the lower bound from the raw Gram matrix.
-/
namespace Bolza.Quasi
open Finset MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 4300000
set_option maxRecDepth 12000

variable {d : ℕ} {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]

private theorem normSquareSum (b : Spectrum H) (v : H) :
    HasSum (fun i => ⟪b.fn i,v⟫_ℝ ^ 2) (‖v‖^2) := by
  have p := (b.complete v).mapL (innerSL ℝ v)
  convert p using 1
  · ext i
    simp only [Function.comp_apply,innerSL_apply,real_inner_smul_right]
    rw [real_inner_comm v (b.fn i),sq]
  · rw [innerSL_apply, real_inner_self_eq_norm_sq]

theorem detect_coordinate {lam : ℕ → ℝ} {c N B δ : ℝ} {f R : Fin d → H} {p : Fin d → K}
    (j : H →ₗᵢ[ℝ] K) (b : Spectrum H)
    (weak : ∀ i k, ⟪b.fn k, R i⟫_ℝ = (withZero lam k - c)*⟪b.fn k, f i⟫_ℝ)
    (g : RawGram p N) (pos : 0 ≤ N) (diff : ∀ i, ‖j (f i) - p i‖ ≤ B)
    (res : ∀ i, ‖R i‖ ≤ δ) (n : 0 ≤ B) (m : 0 ≤ δ) (small : d ≤ 4)
    (S : Finset ℕ) (card : S.card = d) (k : ℕ) (mem : k ∈ S)
    (sep : ∀ i, i = 0 ∨ i-1 ∉ S → 0.5 ≤ |withZero lam i - c|)
    (accuracy : 4*δ + 2*B < N-2*B) :
    ∃ i, ⟪j (b.fn (k+1)),p i⟫_ℝ ≠ 0 := by
  classical
  by_contra! orth
  let A : (Fin d → ℝ) →ₗ[ℝ] ↥(S.erase k) → ℝ :=
    { toFun := fun x i => ⟪b.fn (i.val+1),combine f x⟫_ℝ
      map_add' := by intros; ext; simp [inner_add_right]
      map_smul' := by intros; ext; simp [real_inner_smul_right] }
  have inj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x e
    by_contra ne
    let y := ⟪b.fn (k+1),combine f x⟫_ℝ • b.fn (k+1)
    have coef : ⟪b.fn (k+1),y⟫_ℝ = ⟪b.fn (k+1),combine f x⟫_ℝ := by
      simp only [y, real_inner_smul_right, real_inner_self_eq_norm_sq,
        b.orthogonal.1, one_pow, mul_one]
    have ty : ‖y‖ ≤ 2*B*size x := by
      let D := fun i => j (f i) - p i
      have eq : ⟪j (b.fn (k+1)),combine D x⟫_ℝ = ⟪b.fn (k+1),combine f x⟫_ℝ := by
        simp only [combine_apply,inner_sum,real_inner_smul_right,D,inner_sub_right,
          orth,sub_zero,j.inner_map_map]
      have up := abs_real_inner_le_norm (j (b.fn (k+1))) (combine D x)
      rw [j.norm_map,b.orthogonal.1,one_mul,eq] at up
      unfold y
      rw [norm_smul, Real.norm_eq_abs, b.orthogonal.1, mul_one]
      exact up.trans (combine_error D diff n small x)
    have bound : ‖combine f x‖^2 ≤ 4 * ‖combine R x‖^2 + ‖y‖^2 := by
      apply hasSum_le _ (normSquareSum b (combine f x))
        (((normSquareSum b (combine R x)).mul_left (4:ℝ)).add (normSquareSum b y))
      intro i
      change ⟪b.fn i,combine f x⟫_ℝ^2 ≤ 4 * ⟪b.fn i,combine R x⟫_ℝ^2 + ⟪b.fn i,y⟫_ℝ^2
      by_cases outside : i = 0 ∨ i-1 ∉ S
      · have hR : ⟪b.fn i, combine R x⟫_ℝ =
            (withZero lam i-c)*⟪b.fn i, combine f x⟫_ℝ := by
          simp only [combine_apply, inner_sum, real_inner_smul_right,weak, mul_sum]
          exact sum_congr rfl (fun _ _ => by ring)
        have le : 0.5^2 ≤ (withZero lam i-c)^2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (by norm_num) (sep i outside) 2
        rw [hR,mul_pow]
        linarith only [mul_le_mul_of_nonneg_right le (sq_nonneg ⟪b.fn i,combine f x⟫_ℝ),
          sq_nonneg ⟪b.fn i,y⟫_ℝ]
      cases i with
      | zero => exact (outside (Or.inl rfl)).elim
      | succ l =>
        by_cases h : l = k
        · subst l
          rw [coef]
          exact le_add_of_nonneg_left (by positivity)
        · have hl : l ∈ S.erase k :=
            mem_erase.mpr ⟨h,Classical.byContradiction fun hx => outside (Or.inr hx)⟩
          have z : ⟪b.fn (l+1),combine f x⟫_ℝ = 0 := congrFun e (⟨l,hl⟩ : ↥(S.erase k))
          rw [z,zero_pow (by decide : 2 ≠ 0)]
          positivity
    have up : ‖combine f x‖ ≤ 2*‖combine R x‖ + ‖y‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      linarith only [bound,mul_nonneg (norm_nonneg (combine R x)) (norm_nonneg y)]
    linarith only [up,ty,combine_error R res m small x,combine_lower j g pos diff n small x,
      mul_lt_mul_of_pos_right accuracy (size_pos ne)]
  have rank := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Module.finrank_pi,Fintype.card_fin,Fintype.card_coe] at rank
  rw [← card] at rank
  exact (not_lt_of_ge rank) (card_erase_lt_of_mem mem)

private theorem columnL2 {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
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
theorem Field.detect (a : Field m (withZero lam) t d c D G) {N n : ℝ}
    (gram : RawGram a.p N) (component : n ≤ N) (nonneg : 0 ≤ n)
    (dim : d ≤ 4) (S : Finset ℕ) (card : S.card = d) (k : ℕ) (mem : k ∈ S)
    (sep : ∀ i, i = 0 ∨ i-1 ∉ S → 0.5 ≤ |withZero lam i - c|)
    (accuracy : 4*(3.6*cost D G) + 2*(3.6*|D|) < n-2*(3.6*|D|)) :
    ∃ i, ⟪m.j (m.basis.fn (k+1)),a.p i⟫_ℝ ≠ 0 := by
  have nn : 0 ≤ cost D G := by unfold cost; positivity
  refine detect_coordinate m.j m.basis a.weak gram (nonneg.trans component)
    (B:=3.6*|D|) (δ:=3.6*cost D G) ?_ ?_ (by positivity) (by positivity) dim S card k mem sep ?_
  · intro i
    apply columnL2 m.area _ (abs_nonneg D)
    filter_upwards [a.chart i,Lp.coeFn_sub (m.j (a.f i)) (a.p i)] with z hz e
    rw [e,Pi.sub_apply]
    exact hz.some.error
  · intro i
    rw [← m.j.norm_map]
    apply columnL2 m.area _ nn
    filter_upwards [a.chart i] with z hz
    exact hz.some.residual
  · exact accuracy.trans_le (sub_le_sub component le_rfl)

namespace Cluster
theorem detectT (s : Cluster lam) (a : Field m (withZero lam) .T 3 center
    0.000000000004 0.00000000021) {N : ℝ} (gram : RawGram a.p N) (hN : 0.39 ≤ N)
    (k : ℕ) (hk : k < 3) : ∃ i, ⟪m.j (m.basis.fn (k+1)),a.p i⟫_ℝ ≠ 0 := by
  refine a.detect gram hN (by norm_num) (by decide) s.a s.ca k ((s.indices k).mpr hk)
    ?_ (by norm_num [cost,abs_div])
  intro i hi
  rw [s.indices] at hi
  exact le_trans (by norm_num : (0.5:ℝ) ≤ 1.5) (s.separation i (by omega))

theorem detectU (s : Cluster lam) (a : Field m (withZero lam) .U 4 secondCenter
    0.00000000001 0.0000000006) {N : ℝ} (gram : RawGram a.p N) (hN : 0.20 ≤ N)
    (k : ℕ) (hk : 3 ≤ k) (hk' : k < 7) : ∃ i, ⟪m.j (m.basis.fn (k+1)),a.p i⟫_ℝ ≠ 0 := by
  have kb := (mem_union.mp ((s.seven k).mpr hk')).resolve_left
    (fun m => (not_lt.mpr hk) ((s.indices k).mp m))
  refine a.detect gram hN (by norm_num) (by decide) s.b s.cb k kb
    ?_ (by norm_num [cost,abs_div])
  intro i hi
  cases i with
  | zero => norm_num [withZero,secondCenter,abs_div]
  | succ l =>
    rw [show withZero lam (l+1) = lam l from rfl]
    by_cases lo : l < 3
    · have upper := (abs_le.mp (s.location.1 l lo)).2
      unfold center at upper
      unfold secondCenter
      apply le_trans _ (neg_le_abs _)
      linarith only [upper]
    · have high : 7 ≤ l := by
        apply le_of_not_gt
        intro lower
        have lb := (mem_union.mp ((s.seven l).mpr lower)).resolve_left
          (fun m => lo ((s.indices l).mp m))
        exact (hi.resolve_left (Nat.succ_ne_zero l)) lb
      unfold secondCenter
      apply le_trans _ (le_abs_self _)
      linarith only [s.location.2.2 l high]

theorem nonzero (s : Cluster lam) (a : Field m (withZero lam) .T 3 center
    0.000000000004 0.00000000021) {N : ℝ} (gram : RawGram a.p N) (hN : 0.39 ≤ N)
    (_onto : Function.Surjective m.j) : ∃ i, ⟪m.j (m.basis.fn 1),a.p i⟫_ℝ ≠ 0 :=
  s.detectT a gram hN 0 (by decide)

theorem nonzeroU (s : Cluster lam) (a : Field m (withZero lam) .U 4 secondCenter
    0.00000000001 0.0000000006) {N : ℝ} (gram : RawGram a.p N) (hN : 0.20 ≤ N)
    (_onto : Function.Surjective m.j) : ∃ i, ⟪m.j (m.basis.fn 4),a.p i⟫_ℝ ≠ 0 :=
  s.detectU a gram hN 3 (by decide) (by decide)

#print axioms nonzero
#print axioms nonzeroU
end Cluster
end
end Bolza.Quasi
