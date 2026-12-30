import LSeams
/-! # Counting the actual preimages of a projected rectangle

A list of inverse images on a fundamental rectangle may assign its
endpoints to either adjacent panel. We use uniqueness only in the open
cells, whose omitted boundaries have area zero. -/
namespace Klein.Spline.Deck
open MeasureTheory Real Torus Axis
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 32000

namespace Patches
open Set

variable {X I K : Type} [Fintype I] [DecidableEq K] [MeasurableSpace X]
  {μ : Measure X} {ell : ℝ}

open Finset
theorem sheets_eq {x : X} (u : Projection μ ell) (patch : I → Patch ell)
    (N : Finset ℕ) (tag : ℕ → K) (k : K) (sector : ℕ → I) (pt : ℕ → Plane)
    (h : Plane → ℝ)
    (reg : ∀ j, ∀ p ∈ Q, (patch j).f u p = x → p ∈ inside)
    (valid : ∀ n ∈ N, tag n = k → pt n ∈ Q ∧ (patch (sector n)).f u (pt n) = x)
    (uniq : ∀ n ∈ N, ∀ m ∈ N, tag n = k → tag m = k → sector n = sector m →
      pt n = pt m → n = m)
    (full : ∀ j, ∀ p ∈ inside, (patch j).f u p = x →
      ∃ n ∈ N, tag n = k ∧ sector n = j ∧ pt n = p) :
    (∑ n ∈ N, if tag n = k then h (pt n) else 0) =
      ∑ j, (patch j).push u h x := by
  classical
  let T := (univ : Finset I).filter fun j => x ∈ (patch j).region u
  have t : (∑ j, (patch j).push u h x) = ∑ j ∈ T, (patch j).push u h x := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro j hj hn
    exact indicator_of_not_mem (fun hx => hn (mem_filter.mpr ⟨hj,hx⟩)) _
  rw [t,← sum_filter]
  refine sum_bij (fun n _ => sector n) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨a,b⟩ := mem_filter.mp hn
    have d := valid n a b
    exact mem_filter.mpr ⟨mem_univ _,pt n,d.1,d.2⟩
  · intro n hn m hm eq
    obtain ⟨a,b⟩ := mem_filter.mp hn
    obtain ⟨c,d⟩ := mem_filter.mp hm
    obtain ⟨i,j⟩ := valid n a b
    obtain ⟨s,t'⟩ := valid m c d
    change sector n = sector m at eq
    rw [eq] at j
    exact uniq n a m c b d eq ((patch _).inj u i s (j.trans t'.symm))
  · intro j hj
    obtain ⟨p,hp,hx⟩ := (mem_filter.mp hj).2
    obtain ⟨n,hn,e,z,_⟩ := full j p (reg j p hp hx) hx
    exact ⟨n,mem_filter.mpr ⟨hn,e⟩,z⟩
  · intro n hn
    obtain ⟨a,b⟩ := mem_filter.mp hn
    have d := valid n a b
    exact ((patch _).push_apply u h d.1).symm.trans
      (congrArg ((patch (sector n)).push u h) d.2)

theorem price_sum [IsFiniteMeasure μ] (u : Projection μ ell) (patch : I → Patch ell)
    {h : Plane → ℝ} (ch : Continuous h) {f : X → ℝ}
    (matchings : ∀ᵐ x ∂μ, f x = ∑ j, (patch j).push u h x) :
    Integrable f μ ∧ (∫ x, f x ∂μ) = ∑ j, ∫ x, (patch j).push u h x ∂μ := by
  have i := fun j (_ : j ∈ (univ : Finset I)) => (patch j).push_int u ch
  exact ⟨(integrable_finset_sum _ i).congr (Filter.EventuallyEq.symm matchings),
    (integral_congr_ae matchings).trans (integral_finset_sum _ i)⟩

#print axioms sheets_eq

end Patches
end
end Klein.Spline.Deck
