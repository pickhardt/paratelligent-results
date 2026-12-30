import QHCandidates
import QHLocus
import QHHessian
import QHStab
import QHCount

/-! Orbit and stabilizer on the plane quartic. This upper bound needs
neither the existence of a uniformization nor a count of all the flexes. -/
namespace Klein.Stability.Tiles.Triangulation
open Symmetry.Canonical Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

namespace Flexes
def target (r : Automorphism) := paint r.A ![1,0,0]
theorem nonzero (r : Automorphism) : target r ≠ 0 := by
  intro e
  have h := paint_wedge r.A ![1,0,0] ![0,1,0] ![0,0,1]
  unfold target at e
  rw [e] at h
  apply r.nonsingular
  simpa [wedge,det] using h.symm

theorem locate (r : Automorphism) : ∃ v ∈ candidates, SamePoint (target r) v := by
  have hp : klein (target r) = 0 := r.preserve _ (by simp [klein])
  rcases locus _ (nonzero r) hp (hess_image r) with ⟨i,h⟩|⟨u,y,e,f,h⟩
  · exact ⟨_,mem_union_left _ (mem_image_of_mem _ (mem_univ i)),h⟩
  · exact ⟨_,mem_union_right _ (mem_biUnion.mpr
      ⟨u,param_mem e,mem_image_of_mem _ (seventh_mem f)⟩),h⟩

def label (r : Automorphism) := (locate r).choose

theorem common {r s : Automorphism} (e : label r = label s) :
    SamePoint (target r) (target s) := by
  obtain ⟨a,ha,t⟩ : SamePoint (target r) (label r) := (locate r).choose_spec.2
  obtain ⟨b,hb,v⟩ : SamePoint (target s) (label s) := (locate s).choose_spec.2
  exact ⟨a/b,div_ne_zero ha hb,by rw [t,v,e,smul_smul,div_mul_cancel₀ _ hb]⟩
end Flexes

open Flexes in
theorem projective_bound : ProjectiveBound := by
  classical
  intro T inst f inj
  let g : T → Triple := fun i => Flexes.label (f i)
  have h : Set.MapsTo g ↑(univ : Finset T) ↑candidates :=
    fun i _ => (locate (f i)).choose_spec.1
  have hf (v : Triple) : #{i | g i = v} ≤ 7 := by
    rw [← Fintype.card_coe]
    apply stabilizer _ (fun i => f i.val)
    · exact fun i j t => Subtype.ext (inj _ _ t)
    · intro i j
      exact common ((mem_filter.mp i.property).2.trans (mem_filter.mp j.property).2.symm)
  rw [← card_univ,card_eq_sum_card_fiberwise h]
  apply le_trans (sum_le_card_nsmul _ _ 7 (fun v _ => hf v))
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right 7 Flexes.count

#print axioms projective_bound
end
end Klein.Stability.Tiles.Triangulation
