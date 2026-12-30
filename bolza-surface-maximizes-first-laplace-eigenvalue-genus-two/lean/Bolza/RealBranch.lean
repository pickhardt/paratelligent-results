import RealModuli
import RealBranchRoots

/-! A smooth monic quintic has five different finite zeros. Its
projective branch locus consists of these points and infinity. -/
namespace Bolza.Geo.Quintic
open Set
noncomputable section

theorem horner (p : Quintic) : Horner 5 p.f := by
  obtain ⟨a,b,c,d,e,h⟩ := p.monic
  have eq : p.f = (fun z => z * (z * (z * (z * (z * 1 + a) + b) + c) + d) + e) := by
    funext z
    rw [h]
    ring
  rw [eq]
  exact ((((Horner.one.step a).step b).step c).step d).step e

theorem five (p : Quintic) : {z | p.f z = 0}.ncard = 5 := (p.horner.count p.simple).2

theorem branch_finite (p : Quintic) : p.branch.Finite := by
  rw [branch,singleton_union]
  exact ((p.horner.count p.simple).1.image some).insert none

theorem six (p : Quintic) : p.branch.ncard = 6 := by
  have h : none ∉ some '' {z | p.f z = 0} := by simp
  rw [branch,singleton_union,ncard_insert_of_not_mem h ((p.horner.count p.simple).1.image some),
    ncard_image_of_injective _ (Option.some_injective ℂ),p.five]

#print axioms five
#print axioms branch_finite
#print axioms six
end
end Bolza.Geo.Quintic
