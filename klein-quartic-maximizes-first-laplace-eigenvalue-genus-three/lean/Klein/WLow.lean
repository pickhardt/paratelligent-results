import WSpectral

/-! # Low modes are finite linear combinations

The bound of eleven on the first positive cluster is enough to pass
from regularity of the individual basis modes to regularity of any
eigenfunction at the first level. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 36000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace ScalarBasis
variable {d : Domain H μ ν} {g : ℝ} (b : ScalarBasis d g)

theorem low_index {n : ℕ} (e : b.scalar.eigen n = g) : n < 12 := by
  by_contra! k
  have h := b.scalar.middle (Finset.Icc 1 12) (by
    intro i hi
    obtain ⟨l,u⟩ := Finset.mem_Icc.mp hi
    have q : b.scalar.eigen i = g := le_antisymm
      ((b.scalar.monotone (u.trans k)).trans_eq e)
      (b.scalar.one.symm.trans_le (b.scalar.monotone l))
    rw [q]
    exact ⟨b.scalar.first.1.le, by linarith only [b.scalar.first.2]⟩)
  norm_num at h

variable [CompleteSpace H]

theorem finite_reconstruction (x : H) (s : Finset ℕ)
    (h : ∀ n, n ∉ s → b.coeff (d.u x) n = 0) :
    x = ∑ n ∈ s, b.coeff (d.u x) n • b.mode n := by
  apply b.faithful
  rw [map_sum]
  have hs := b.onb.hasSum_repr (d.u x)
  simp only [b.repr, b.onb_apply] at hs
  simp only [map_smul]
  exact hs.unique (hasSum_sum_of_ne_finset_zero (fun n hn => by rw [h n hn,zero_smul]))

include b in
theorem constant (x : H) (hx : d.calculus.global x) (e : d.lap x = 0) :
    ∃ c : ℝ, x = c • b.mode 0 := by
  have h := b.finite_reconstruction x {0} (by
    intro n hn
    have pn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by simpa using hn)
    have p : 0 < b.scalar.eigen n :=
      (show 0 < g by linarith only [b.scalar.lower]).trans_le
        (b.scalar.one.symm.trans_le (b.scalar.monotone pn))
    apply (mul_eq_zero.mp (show b.scalar.eigen n * b.coeff (d.u x) n = 0 by
      rw [←b.diagonal hx,e,map_zero]; rfl)).resolve_left p.ne')
  exact ⟨_,by simpa only [Finset.sum_singleton] using h⟩

theorem span (x : H) (hx : d.calculus.global x) (e : d.lap x = g • d.u x) :
    x ∈ Submodule.span ℝ (Set.range (fun i : {j // b.scalar.eigen j = g} => b.mode i.val)) := by
  classical
  let s := (Finset.range 12).filter (fun n => b.scalar.eigen n = g)
  have h := b.finite_reconstruction x s (by
    intro n hn
    have ne : b.scalar.eigen n ≠ g := fun h => hn
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (b.low_index h),h⟩)
    have a := b.diagonal hx n
    rw [e,map_smul,Pi.smul_apply,smul_eq_mul] at a
    exact (mul_eq_zero.mp (show (b.scalar.eigen n-g)*b.coeff (d.u x) n = 0 by
      rw [sub_mul,a,sub_self])).resolve_left (sub_ne_zero.mpr ne))
  rw [h]
  apply Submodule.sum_mem
  intro n hn
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨⟨n,(Finset.mem_filter.mp hn).2⟩,rfl⟩

#print axioms constant
#print axioms span
end ScalarBasis
end
end Klein.Stability.Tiles.Triangulation.Standard

