import NineteenCluster

/-! # Spectral projections at the bottom of the two clusters

The projectors use the exact eigenspaces, even if a cluster splits.
To prove commutation we test against each basis vector and expand its
pullback by an isometry. Block diagonality kills the complementary terms. -/

namespace Bolza.Quasi
open Finset
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 2800000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {lam : ℕ → ℝ}

/-- A finite orthogonal projection, with the constant mode indexed by 0. -/
def Spectrum.select (b : Spectrum H) (S : Finset ℕ) : H →ₗ[ℝ] H where
  toFun x := ∑ j ∈ S, ⟪b.fn j,x⟫_ℝ • b.fn j
  map_add' x y := by simp [inner_add_right,add_smul,sum_add_distrib]
  map_smul' a x := by simp [real_inner_smul_right,smul_sum,mul_smul]

theorem Spectrum.select_coeff (b : Spectrum H) (S : Finset ℕ) (x : H) (i : ℕ) :
    ⟪b.fn i,b.select S x⟫_ℝ = if i ∈ S then ⟪b.fn i,x⟫_ℝ else 0 := by
  change ⟪b.fn i,∑ j ∈ S, ⟪b.fn j,x⟫_ℝ • b.fn j⟫_ℝ = _
  by_cases h : i ∈ S
  · rw [if_pos h]
    exact b.orthogonal.inner_right_sum (fun j => ⟪b.fn j,x⟫_ℝ) h
  rw [if_neg h,inner_sum]
  apply sum_eq_zero
  intro j hj
  have ne : i ≠ j := by rintro rfl; exact h hj
  rw [real_inner_smul_right,b.orthogonal.inner_eq_zero ne,mul_zero]

theorem Spectrum.coeff_ext (b : Spectrum H) {x y : H}
    (h : ∀ i, ⟪b.fn i,x⟫_ℝ = ⟪b.fn i,y⟫_ℝ) : x = y := by
  have k := b.complete x
  simp_rw [h] at k
  exact k.unique (b.complete y)

private theorem moved (b : Spectrum H) (A : H ≃ₗᵢ[ℝ] H) (x : H) (i : ℕ) :
    HasSum (fun j => ⟪b.fn j,x⟫_ℝ * ⟪b.fn i,A (b.fn j)⟫_ℝ) ⟪b.fn i,A x⟫_ℝ := by
  have pull (z : H) : ⟪A.symm (b.fn i),z⟫_ℝ = ⟪b.fn i,A z⟫_ℝ := by
    rw [← A.inner_map_map (A.symm (b.fn i)) z,A.apply_symm_apply]
  have h := (b.complete x).mapL (innerSL ℝ (A.symm (b.fn i)))
  simpa only [Function.comp_def,innerSL_apply,real_inner_smul_right,pull,map_smul] using h

theorem Spectrum.commute_of_coeff (b : Spectrum H) (P : H →ₗ[ℝ] H)
    (c : ℝ) (coeff : ∀ x i, ⟪b.fn i,P x⟫_ℝ =
      if withZero lam i = c then ⟪b.fn i,x⟫_ℝ else 0)
    (A : H ≃ₗᵢ[ℝ] H)
    (block : ∀ i j, withZero lam i ≠ withZero lam j → ⟪b.fn i,A (b.fn j)⟫_ℝ = 0)
    (x : H) : P (A x) = A (P x) := by
  apply b.coeff_ext
  intro i
  rw [coeff]
  have h := moved b A (P x) i
  by_cases hi : withZero lam i = c
  · rw [if_pos hi]
    have eq : (fun j => ⟪b.fn j,P x⟫_ℝ * ⟪b.fn i,A (b.fn j)⟫_ℝ) =
        (fun j => ⟪b.fn j,x⟫_ℝ * ⟪b.fn i,A (b.fn j)⟫_ℝ) := by
      funext j
      rw [coeff]
      by_cases hj : withZero lam j = c
      · rw [if_pos hj]
      rw [block i j (fun e => hj (e.symm.trans hi)),mul_zero,mul_zero]
    rw [eq] at h
    exact (moved b A x i).unique h
  rw [if_neg hi]
  have eq : (fun j => ⟪b.fn j,P x⟫_ℝ * ⟪b.fn i,A (b.fn j)⟫_ℝ) = (fun _ : ℕ => (0 : ℝ)) := by
    funext j
    rw [coeff]
    by_cases hj : withZero lam j = c
    · rw [block i j (fun e => hi (e.trans hj)),mul_zero]
    rw [if_neg hj,zero_mul]
  rw [eq] at h
  exact hasSum_zero.unique h

def firstSet (lam : ℕ → ℝ) : Finset ℕ :=
  (Icc 1 3).filter fun i => withZero lam i = lam 0

def secondSet (lam : ℕ → ℝ) : Finset ℕ :=
  (Icc 4 7).filter fun i => withZero lam i = lam 3

def firstP (lam : ℕ → ℝ) (b : Spectrum H) : H →ₗ[ℝ] H := b.select (firstSet lam)
def secondP (lam : ℕ → ℝ) (b : Spectrum H) : H →ₗ[ℝ] H := b.select (secondSet lam)

namespace Cluster
variable (s : Cluster lam)
include s

theorem mem_firstSet (i : ℕ) : i ∈ firstSet lam ↔ withZero lam i = lam 0 := by
  rw [firstSet,mem_filter,mem_Icc]
  refine ⟨fun k => k.2,fun h => ⟨?_,h⟩⟩
  by_contra k
  have l := s.separation i (by omega)
  rw [h] at l
  linarith only [l,s.location.1 0 (by decide)]

theorem mem_secondSet (i : ℕ) : i ∈ secondSet lam ↔ withZero lam i = lam 3 := by
  rw [secondSet,mem_filter,mem_Icc]
  refine ⟨fun k => k.2,fun h => ⟨?_,h⟩⟩
  have u := abs_le.mp (s.location.2.1 3 (by decide) (by decide))
  unfold secondCenter at u
  rcases i with _ | i
  · change 0 = lam 3 at h
    linarith
  change lam i = lam 3 at h
  have l : i ∈ s.a ∪ s.b := (s.low i).mp (by linarith)
  have k : i ∉ s.a := fun h' => by have := (s.first_iff i).mpr h'; linarith
  rw [s.seven] at l
  rw [s.indices] at k
  omega

theorem first_coeff (b : Spectrum H) (x : H) (i : ℕ) :
    ⟪b.fn i,firstP lam b x⟫_ℝ = if withZero lam i = lam 0 then ⟪b.fn i,x⟫_ℝ else 0 := by
  simp only [firstP,b.select_coeff,s.mem_firstSet]

theorem second_coeff (b : Spectrum H) (x : H) (i : ℕ) :
    ⟪b.fn i,secondP lam b x⟫_ℝ = if withZero lam i = lam 3 then ⟪b.fn i,x⟫_ℝ else 0 := by
  simp only [secondP,b.select_coeff,s.mem_secondSet]

theorem commute (b : Spectrum H) (A : H ≃ₗᵢ[ℝ] H)
    (block : ∀ i j, withZero lam i ≠ withZero lam j → ⟪b.fn i,A (b.fn j)⟫_ℝ = 0)
    (x : H) : firstP lam b (A x) = A (firstP lam b x) :=
  b.commute_of_coeff (lam:=lam) _ _ (s.first_coeff b) A block x

theorem commute_second (b : Spectrum H) (A : H ≃ₗᵢ[ℝ] H)
    (block : ∀ i j, withZero lam i ≠ withZero lam j → ⟪b.fn i,A (b.fn j)⟫_ℝ = 0)
    (x : H) : secondP lam b (A x) = A (secondP lam b x) :=
  b.commute_of_coeff (lam:=lam) _ _ (s.second_coeff b) A block x

#print axioms first_coeff
#print axioms second_coeff
#print axioms commute
#print axioms commute_second
end Cluster
end
end Bolza.Quasi
