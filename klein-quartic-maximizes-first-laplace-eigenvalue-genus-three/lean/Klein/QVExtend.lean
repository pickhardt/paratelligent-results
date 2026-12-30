import QVSheet
import QDFlex
import QDLaws

/-! The three coordinate vertices are limits of points on the cyclic
cover. A single analytic flex chart and its cyclic rotations suffice. -/
namespace Klein.Stability.Tiles.Triangulation
open Symmetry.Canonical Filter Topology Jets
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 29000

namespace CyclicCover
variable (H : Triple → ℂ) (s : ConeSection Cone 2 H)
  (e : ∀ u y z : ℂ, Sheet u y z → H ![1,y,z] = 0)
include s e

private theorem interior (p : Triple) (hp : Cone p) (hn : ∀ i, p i ≠ 0) : H p = 0 := by
  let y := p 1 / p 0
  let z := p 2 / p 0
  have a := hn 0
  have eq : p = p 0 • ![1,y,z] := by
    funext i
    fin_cases i <;> simp [y,z] <;> field_simp
  have k := hp.2
  rw [eq,klein_smul] at k
  obtain ⟨v,hv⟩ := fiber (y:=y) (z:=z) (div_ne_zero (hn 1) a) (div_ne_zero (hn 2) a)
    ((mul_eq_zero.mp k).resolve_left (pow_ne_zero 4 a))
  rw [eq,s.scale _ hv.lies _ a,e _ _ _ hv,mul_zero]

private theorem vertex (r : Fin 3 → Fin 3) (i : Fin 3) (hi : r i = 2)
    (rot : ∀ p : Triple, klein (p ∘ r) = klein p) (c : ℂ) (hc : c ≠ 0) :
    H (c • (![0,0,1] ∘ r : Triple)) = 0 := by
  obtain ⟨a⟩ := flex_exists
  let f := fun t => a.P t ∘ r
  have k : ∀ᶠ t in 𝓝 (0:ℂ), Cone (f t) := by
    filter_upwards [a.local_model] with t ht
    refine ⟨?_,(rot (a.P t)).trans ht.1.curve⟩
    intro u
    simpa [f,hi,Flex.P] using congrFun u i
  have ana (j : Fin 3) : Hol (fun t => f t j) := by
    change Hol (fun t => a.P t (r j))
    generalize r j = l
    fin_cases l
    · exact a.holo
    · exact analyticAt_id
    · exact analyticAt_const
  have hol := s.hol _ ana k
  have limit : Tendsto (fun t => H (f t)) (𝓝[≠] (0:ℂ)) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [k.filter_mono nhdsWithin_le_nhds,a.cubic.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht h hx
    have z : t ≠ 0 := hx
    have y : a.x t ≠ 0 := by
      intro he
      rw [he,zero_mul] at h
      exact neg_ne_zero.mpr (pow_ne_zero 3 z) h.symm
    symm
    apply interior H s e _ ht
    intro j
    change a.P t (r j) ≠ 0
    generalize r j = l
    fin_cases l
    · exact y
    · exact z
    · exact one_ne_zero
  have zero : H (f 0) = 0 :=
    tendsto_nhds_unique (hol.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) limit
  have g : f 0 = ![0,0,1] ∘ r := by simp [f,Flex.P,a.at_zero]
  rw [← g,s.scale _ k.self_of_nhds _ hc,zero,mul_zero]

theorem all_points : ∀ p, Cone p → H p = 0 := by
  intro p hp
  by_cases nx : p 0 = 0
  · rcases flex_support hp.1 hp.2 nx with ⟨ny,nz⟩|⟨nz,ny⟩
    · have a : p = p 2 • (![0,0,1] ∘ id : Triple) := by
        funext i
        fin_cases i <;> simp [nx,ny]
      rw [a]
      exact vertex H s e id 2 rfl (fun _ => rfl) _ nz
    · have a : p = p 1 • (![0,0,1] ∘ ![1,2,0] : Triple) := by
        funext i
        fin_cases i <;> simp [nx,nz]
      rw [a]
      exact vertex H s e ![1,2,0] 1 rfl (by intro v; simp [klein]; ring) _ ny
  by_cases nz : p 1 = 0 ∨ p 2 = 0
  · have h := hp.2
    have yz : p 1 = 0 ∧ p 2 = 0 := by
      rcases nz with n|n
      · exact ⟨n, by simpa [klein,n,nx] using h⟩
      · exact ⟨by simpa [klein,n,nx] using h,n⟩
    have a : p = p 0 • (![0,0,1] ∘ ![2,0,1] : Triple) := by
      funext i
      fin_cases i <;> simp [yz.1,yz.2]
    rw [a]
    exact vertex H s e ![2,0,1] 0 rfl (by intro v; simp [klein]; ring) _ nx
  push_neg at nz
  apply interior H s e p hp
  intro i
  fin_cases i
  · exact nx
  · exact nz.1
  · exact nz.2

#print axioms all_points
end CyclicCover
end
end Klein.Stability.Tiles.Triangulation
