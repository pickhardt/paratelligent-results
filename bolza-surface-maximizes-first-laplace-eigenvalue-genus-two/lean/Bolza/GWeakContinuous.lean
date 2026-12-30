import GWeakData
import GSplitLpBase

/-! # Positive continuous representative of the shifted resolvent

The domain assumptions are stability under constants and the normal
contraction u ↦ |u|, and regularity for continuous scalar data. Testing
against the contracted pair proves positivity for a nonnegative source.
The normalized resolvent is twice the scalar component of the weak solver.
-/
namespace Bolza.Green.WeakGraph
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 17000

variable {X L : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
    {D : WeakGraph (Lp ℝ 2 μ) L}

def absolute (u : C(X,ℝ)) : C(X,ℝ) := ⟨fun x => |u x|,u.continuous.abs⟩

local notation "j" => ContinuousMap.toLp 2 μ ℝ

def energySet (D : WeakGraph (Lp ℝ 2 μ) L) : Set (Lp ℝ 2 μ × ℝ) :=
  {z | ∃ d : L, (z.1,d) ∈ D.space ∧ ‖d‖ ≤ z.2}

structure Domain (D : WeakGraph (Lp ℝ 2 μ) L) : Prop where
  const : (j (1:C(X,ℝ)),0) ∈ D.space
  abs : ∀ (u : C(X,ℝ)) (b : L), (j u,b) ∈ D.space →
    (j (absolute u),‖b‖) ∈ closure D.energySet
  regular : ∀ f : C(X,ℝ), ∃ u : C(X,ℝ), j u = (D.solve (j f,0)).1

namespace Domain
variable (data : Domain D)

def lift (f : C(X,ℝ)) := (data.regular f).choose

theorem lift_eq (f : C(X,ℝ)) : j (data.lift f) = (D.solve (j f,0)).1 :=
  (data.regular f).choose_spec

variable [μ.IsOpenPosMeasure]

def resolvent : C(X,ℝ) →ₗ[ℝ] C(X,ℝ) where
  toFun f := (2:ℝ) • data.lift f
  map_add' f g := by
    apply ContinuousMap.toLp_injective (p:=2) (𝕜:=ℝ) μ
    rw [map_add,map_smul,map_smul,map_smul,lift_eq,lift_eq,lift_eq,map_add,
      show (j f + j g,(0:L)) = (j f,(0:L)) + (j g,0) by simp,map_add,Prod.fst_add,smul_add]
  map_smul' r f := by
    apply ContinuousMap.toLp_injective (p:=2) (𝕜:=ℝ) μ
    rw [map_smul,map_smul,map_smul,lift_eq,lift_eq,map_smul,
      show (r • j f,(0:L)) = r • (j f,(0:L)) by simp,map_smul,Prod.smul_fst]
    exact smul_comm _ _ _

theorem resolvent_eq (f : C(X,ℝ)) :
    j (data.resolvent f) = (2:ℝ) • (D.solve (j f,0)).1 := by
  change j ((2:ℝ) • data.lift f) = _
  rw [map_smul,lift_eq]

theorem one : data.resolvent 1 = 1 := by
  apply ContinuousMap.toLp_injective (p:=2) (𝕜:=ℝ) μ
  let a := j (1:C(X,ℝ))
  have h : (a,(0:L)) = D.solve ((2:ℝ) • (a,(0:L))) := by
    apply D.unique _ data.const
    intro v _
    simp only [a,Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,inner_zero_left,mul_zero,
      zero_add,add_zero]
  rw [map_smul] at h
  rw [resolvent_eq]
  exact (congrArg Prod.fst h).symm

theorem selfAdjoint (f g : C(X,ℝ)) :
    (∫ x, f x * data.resolvent g x ∂μ) = ∫ x, data.resolvent f x * g x ∂μ := by
  rw [← lp_inner_integral,← lp_inner_integral,resolvent_eq,resolvent_eq,
    real_inner_smul_left,real_inner_smul_right,D.adjoint]

theorem positive (f : C(X,ℝ)) (hf : ∀ x, 0 ≤ f x) (x : X) :
    0 ≤ data.resolvent f x := by
  let u := data.lift f
  let v := absolute u
  have e : j u = (D.solve (j f,0)).1 := data.lift_eq f
  let b := (D.solve (j f,0)).2
  have hb : (j u,b) ∈ D.space := by rw [e]; exact D.mem _
  have unit : ‖j v‖^2 = ‖j u‖^2 := by
    rw [lp_integral_sq,lp_integral_sq]
    exact integral_congr_ae (ae_of_all _ fun y => sq_abs (u y))
  have improves : ⟪j f,j u⟫_ℝ ≤ ⟪j f,j v⟫_ℝ := by
    rw [lp_inner_integral,lp_inner_integral]
    apply integral_mono (show Integrable (fun y => f y * u y) μ from
      (f.continuous.mul u.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (show Integrable (fun y => f y * v y) μ from
      (f.continuous.mul v.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    exact fun y => mul_le_mul_of_nonneg_left (le_abs_self (u y)) (hf y)
  have t : ⟪j f,j v⟫_ℝ ≤ ‖b‖*‖b‖ + 2*⟪j u,j v⟫_ℝ := by
    have bound : closure D.energySet ⊆
        {z : Lp ℝ 2 μ × ℝ | ⟪j f,z.1⟫_ℝ ≤ ‖b‖*z.2 + 2*⟪j u,z.1⟫_ℝ} := by
      apply closure_minimal _
        (isClosed_le (continuous_const.inner continuous_fst)
         ((continuous_const.mul continuous_snd).add (continuous_const.mul (continuous_const.inner continuous_fst))))
      rintro z ⟨d,hd,small⟩
      change ⟪j f,z.1⟫_ℝ ≤ ‖b‖*z.2 + 2*⟪j u,z.1⟫_ℝ
      have w : ⟪b,d⟫_ℝ + 2*⟪j u,z.1⟫_ℝ = ⟪j f,z.1⟫_ℝ := by
        rw [e]
        exact (D.test (j f,0) hd).trans (by rw [inner_zero_left,add_zero])
      rw [← w]
      exact add_le_add_right ((real_inner_le_norm b d).trans
        (mul_le_mul_of_nonneg_left small (norm_nonneg _))) _
    exact bound (data.abs u b hb)
  have q : ‖b‖^2 + 2*‖j u‖^2 = ⟪j f,j u⟫_ℝ := by
    rw [e]
    exact (D.scalar _).test
  have diff : j u = j v := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    have h := norm_sub_sq_real (j u) (j v)
    linarith only [h,unit,improves,t,q,sq_nonneg ‖j u-j v‖]
  have same : u = v := ContinuousMap.toLp_injective μ diff
  have nn : 0 ≤ u x := by rw [same]; exact abs_nonneg (u x)
  change 0 ≤ (2:ℝ) * u x
  exact mul_nonneg zero_le_two nn

theorem invariant (U : Lp ℝ 2 μ ≃ₗᵢ[ℝ] Lp ℝ 2 μ) (V : L ≃ₗᵢ[ℝ] L)
    (inv : ∀ v : Lp ℝ 2 μ × L, (U v.1,V v.2) ∈ D.space ↔ v ∈ D.space)
    (f : C(X,ℝ)) (hf : U (j f) = j f) :
    U (j (data.resolvent f)) = j (data.resolvent f) := by
  have h := D.commutes U V inv (j f,0)
  simp only [hf,map_zero] at h
  rw [resolvent_eq,map_smul]
  exact congrArg ((2:ℝ) • ·) (congrArg Prod.fst h.symm)

#print axioms resolvent_eq
#print axioms positive
#print axioms one
#print axioms selfAdjoint
#print axioms invariant
end Domain
end
end Bolza.Green.WeakGraph
