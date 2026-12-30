import EighteenModesPatch
import Mathlib.MeasureTheory.Function.L2Space
import Heat
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Linear combinations of raw and glued components

A near-isometry of the raw family and separate component error bounds
suffice. The glued and residual Gram matrices need not be scalar.
We obtain both spectral sums directly from a Hilbert basis. -/
namespace Bolza.Quasi
open Finset
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2100000

variable {d : ℕ} {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]

def combine (f : Fin d → H) : (Fin d → ℝ) →ₗ[ℝ] H where
  toFun x := ∑ i, x i • f i
  map_add' x y := by simp [add_smul, sum_add_distrib]
  map_smul' a x := by simp [smul_sum, mul_smul]

theorem combine_apply (f : Fin d → H) (x : Fin d → ℝ) :
    combine f x = ∑ i, x i • f i := rfl

def size (x : Fin d → ℝ) := Real.sqrt (∑ i, (x i)^2)

theorem size_pos {x : Fin d → ℝ} (ne : x ≠ 0) : 0 < size x := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp ne
  exact Real.sqrt_pos.mpr (Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero h⟩)

theorem combine_error (f : Fin d → H) {B : ℝ} (bd : ∀ i, ‖f i‖ ≤ B)
    (n : 0 ≤ B) (small : d ≤ 4) (x : Fin d → ℝ) :
    ‖combine f x‖ ≤ 2 * B * size x := by
  have s : (∑ i, |x i|) ≤ 2*size x := by
    have c := sum_mul_sq_le_sq_mul_sq univ (fun i => |x i|) (fun _ => (1:ℝ))
    simp only [mul_one,sq_abs,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at c
    have a : (d:ℝ) ≤ 4 := by exact_mod_cast small
    have u : 0 ≤ ∑ i, x i^2 := sum_nonneg fun _ _ => sq_nonneg _
    have p : 0 ≤ size x := Real.sqrt_nonneg _
    have q : (size x)^2 = ∑ i, x i^2 := Real.sq_sqrt u
    nlinarith only [p,q,c,mul_le_mul_of_nonneg_left a u]
  rw [combine_apply]
  calc
    _ ≤ ∑ i, ‖x i • f i‖ := norm_sum_le _ _
    _ ≤ ∑ i, |x i| * B := sum_le_sum (fun i _ => by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (bd i) (abs_nonneg _))
    _ ≤ _ := by rw [← sum_mul]; linarith only [mul_le_mul_of_nonneg_right s n]

/-- Scalar Gram law on the *unglued* components only. -/
def RawGram (f : Fin d → K) (N : ℝ) : Prop :=
  ∀ i j, ⟪f i,f j⟫_ℝ = if i=j then N^2 else 0

theorem RawGram.norm {f : Fin d → K} {N : ℝ} (g : RawGram f N) (pos : 0 ≤ N)
    (x : Fin d → ℝ) : ‖combine f x‖ = N * size x := by
  have e : ‖combine f x‖^2 = (N * size x)^2 := by
    rw [← real_inner_self_eq_norm_sq, combine_apply, sum_inner, mul_pow,
      show size x ^ 2 = ∑ i, x i ^ 2 from Real.sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _)),
      mul_sum]
    apply sum_congr rfl
    intro i _
    simp_rw [inner_sum,real_inner_smul_left,real_inner_smul_right]
    rw [sum_eq_single i]
    · rw [g i i,if_pos rfl]; ring
    · intro j _ ne
      rw [g i j,if_neg (Ne.symm ne),mul_zero,mul_zero]
    · simp
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg pos (Real.sqrt_nonneg _))).mp e

theorem combine_lower {f : Fin d → H} {p : Fin d → K} {N B : ℝ}
    (j : H →ₗᵢ[ℝ] K) (g : RawGram p N) (pos : 0 ≤ N)
    (diff : ∀ i, ‖j (f i) - p i‖ ≤ B)
    (n : 0 ≤ B) (small : d ≤ 4) (x : Fin d → ℝ) :
    (N-2*B)*size x ≤ ‖combine f x‖ := by
  have close := combine_error (fun i => j (f i) - p i) diff n small x
  have h : combine (fun i => j (f i) - p i) x = j (combine f x) - combine p x := by
    simp only [combine_apply,smul_sub, sum_sub_distrib, map_sum, map_smul]
  rw [h] at close
  have k := norm_sub_norm_le (combine p x) (j (combine f x))
  rw [norm_sub_rev, g.norm pos, j.norm_map] at k
  linarith only [k,close]

/-- An eigenbasis of the positive spectral subspace. -/
structure Spectrum (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  fn : ℕ → H
  orthogonal : Orthonormal ℝ fn
  complete : ∀ v : H, HasSum (fun i => ⟪fn i,v⟫_ℝ • fn i) v

private theorem parseval (b : Spectrum H) (v : H) :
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
theorem count {lam : ℕ → ℝ} {c r N B δ : ℝ} {f R : Fin d → H} {p : Fin d → K}
    (j : H →ₗᵢ[ℝ] K) (b : Spectrum H)
    (weak : ∀ i k, ⟪b.fn k, R i⟫_ℝ = (lam k - c)*⟪b.fn k, f i⟫_ℝ)
    (g : RawGram p N) (pos : 0 ≤ N) (diff : ∀ i, ‖j (f i) - p i‖ ≤ B)
    (res : ∀ i, ‖R i‖ ≤ δ) (n : 0 ≤ B) (m : 0 ≤ δ) (small : d ≤ 4)
    (budget : Budget lam) (u : c+r ≤ 8.24956) (pr : 0 ≤ r)
    (accuracy : 2*δ < r*(N-2*B)) :
    ∃ t : Finset ℕ, t.card = d ∧ ∀ i ∈ t, |lam i - c| ≤ r := by
  classical
  let s := (windowFinite budget u).toFinset
  have member (i : ℕ) : i ∈ s ↔ |lam i-c| ≤ r := Set.Finite.mem_toFinset _
  let A : (Fin d → ℝ) →ₗ[ℝ] ↥s → ℝ :=
    { toFun := fun x i => ⟪b.fn i.val,combine f x⟫_ℝ
      map_add' := by intros; ext; simp [inner_add_right]
      map_smul' := by intros; ext; simp [real_inner_smul_right] }
  have inj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x e
    by_contra ne
    have lower : r^2 * ‖combine f x‖^2 ≤ ‖combine R x‖^2 := by
      apply hasSum_le _ ((parseval b (combine f x)).mul_left (r^2)) (parseval b (combine R x))
      intro i
      by_cases h : i ∈ s
      · have z : ⟪b.fn i, combine f x⟫_ℝ = 0 := congrFun e (⟨i,h⟩ : ↥s)
        rw [z]; simpa using sq_nonneg ⟪b.fn i,combine R x⟫_ℝ
      · have l : r ≤ |lam i-c| := (lt_of_not_ge (mt (member i).mpr h)).le
        have a : r^2 ≤ (lam i-c)^2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ pr l 2
        have hR : ⟪b.fn i, combine R x⟫_ℝ = (lam i-c)*⟪b.fn i, combine f x⟫_ℝ := by
          simp only [combine_apply, inner_sum, real_inner_smul_right,weak, mul_sum]
          exact sum_congr rfl (fun _ _ => by ring)
        rw [hR,mul_pow]
        exact mul_le_mul_of_nonneg_right a (sq_nonneg _)
    have hi := (combine_error R res m small x).trans_lt
      (mul_lt_mul_of_pos_right accuracy (size_pos ne))
    have lo := mul_le_mul_of_nonneg_left (combine_lower j g pos diff n small x) pr
    have strict : ‖combine R x‖ < r * ‖combine f x‖ := by linarith only [hi,lo]
    exact (not_lt.mpr lower) (by rw [← mul_pow]; exact pow_lt_pow_left₀ strict (norm_nonneg _) (by decide))
  have rank := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Module.finrank_pi,Fintype.card_fin,Fintype.card_coe] at rank
  obtain ⟨t,sub,card⟩ := Finset.exists_subset_card_eq rank
  exact ⟨t,card,fun i hi => (member i).mp (sub hi)⟩

#print axioms count
end
end Bolza.Quasi


/-! # Three families in a common measured eigenfunction model

The input is a spectral resolution on the positive spectral subspace
and columns of functions with the weak Laplacian identity, local jet
data at overlaps, and a raw Gram matrix of the unglued polynomials.
The two-sided estimate uses no dimension or multiplicity hypotheses on
any spectral interval. -/
namespace Bolza.Quasi
open MeasureTheory Finset
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000

private theorem mass_bound {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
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

structure Model where
  X : Type
  [meas : MeasurableSpace X]
  μ : Measure X
  [finite : IsFiniteMeasure μ]
  area : μ.real Set.univ = 4*Real.pi
  H : Type
  [normed : NormedAddCommGroup H]
  [ips : InnerProductSpace ℝ H]
  j : H →ₗᵢ[ℝ] Lp ℝ 2 μ
  basis : Spectrum H

attribute [local instance] Model.meas Model.finite Model.normed Model.ips

/-- The unglued column p is an L² function. The glued component f
and its shifted Laplacian R belong to the positive spectral subspace. -/
structure Field (m : Model) (lam : ℕ → ℝ) (t : Radial.Family) (d : ℕ) (c D G : ℝ) where
  p : Fin d → Lp ℝ 2 m.μ
  f : Fin d → m.H
  R : Fin d → m.H
  weak : ∀ i k, ⟪m.basis.fn k,R i⟫_ℝ = (lam k - c)*⟪m.basis.fn k,f i⟫_ℝ
  chart : ∀ i, ∀ᵐ z ∂m.μ, Nonempty (Patch t D G (m.j (f i) z - p i z) (m.j (R i) z))

variable {m : Model} {lam : ℕ → ℝ} {t : Radial.Family} {d : ℕ} {c D G : ℝ}

theorem Field.window (a : Field m lam t d c D G) {N n r : ℝ}
    (gram : RawGram a.p N) (component : n ≤ N) (nonneg : 0 ≤ n)
    (dim : d ≤ 4) (budget : Budget lam) (u : c+r ≤ 8.24956) (pr : 0 ≤ r)
    (accuracy : 2*(3.6*cost D G) < r*(n-2*(3.6*|D|))) :
    ∃ s : Finset ℕ, s.card = d ∧ ∀ i ∈ s, |lam i - c| ≤ r := by
  have nn : 0 ≤ cost D G := by unfold cost; positivity
  refine count m.j m.basis a.weak gram (nonneg.trans component)
    (B:=3.6*|D|) (δ:=3.6*cost D G) ?_ ?_ (by positivity) (by positivity) dim budget u pr ?_
  · intro i
    apply mass_bound m.area _ (abs_nonneg D)
    filter_upwards [a.chart i,Lp.coeFn_sub (m.j (a.f i)) (a.p i)] with z hz e
    rw [e,Pi.sub_apply]
    exact hz.some.error
  · intro i
    rw [← m.j.norm_map]
    apply mass_bound m.area _ nn
    filter_upwards [a.chart i] with z hz
    exact hz.some.residual
  · exact accuracy.trans_le (mul_le_mul_of_nonneg_left
      (sub_le_sub component le_rfl) pr)

structure Triple (lam : ℕ → ℝ) where
  model : Model
  T : Field model lam .T 3 center 0.000000000004 0.00000000021
  U : Field model lam .U 4 5.3536013411889699167003161 0.00000000001 0.0000000006
  E : Field model lam .E 2 8.2495548152006576577748647 0.00000000001 0.0000000006

def Bands (lam : ℕ → ℝ) : Prop :=
  ∃ (t : Triple lam) (f u h : ℝ),
    RawGram t.T.p f ∧ RawGram t.U.p u ∧ RawGram t.E.p h ∧
    0.39 ≤ f ∧ 0.20 ≤ u ∧ 0.83 ≤ h

theorem Bands.enclosure {gap : ℝ} (q : Bands lam) (budget : Budget lam)
    (first : lam 0 = gap) (minimal : ∀ i, gap ≤ lam i) :
    3.838886 ≤ gap ∧ gap ≤ 3.838889 := by
  obtain ⟨t,_,_,_,tf,tu,th,f,u,h⟩ := q
  obtain ⟨a,ca,ma⟩ := t.T.window (r:=0.0000005) tf f (by norm_num) (by decide) budget
    (by norm_num [center]) (by norm_num) (by norm_num [cost,abs_div])
  obtain ⟨b,cb,mb⟩ := t.U.window (r:=0.000003) tu u (by norm_num) (by decide) budget
    (by norm_num) (by norm_num) (by norm_num [cost,abs_div])
  obtain ⟨c,cc,mc⟩ := t.E.window (r:=0.000003) th h (by norm_num) (by decide) budget
    (by norm_num) (by norm_num) (by norm_num [cost,abs_div])
  have ab : Disjoint a b := by
    apply Finset.disjoint_left.mpr
    intro i ia ib
    have v := (abs_le.mp (ma i ia)).2
    unfold center at v
    linarith only [v,(abs_le.mp (mb i ib)).1]
  have abc : Disjoint (a ∪ b) c := by
    apply Finset.disjoint_left.mpr
    intro i iab ic
    have l := (abs_le.mp (mc i ic)).1
    rcases Finset.mem_union.mp iab with ia|ib
    · have v := (abs_le.mp (ma i ia)).2
      unfold center at v
      linarith only [v,l]
    · linarith only [l,(abs_le.mp (mb i ib)).2]
  have low := HeatData.enclosure ⟨lam,first,budget,a,b,c,ab,abc,⟨ca,cb,cc⟩,ma,mb,mc⟩
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < a.card by omega)
  have high := (abs_le.mp (ma i hi)).2
  unfold center at low high
  constructor <;> linarith only [high,low,minimal i]

#print axioms Field.window
#print axioms Bands.enclosure
end
end Bolza.Quasi
