import NRRoots

namespace Klein.Stability.Symmetry.Canonical
open Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6900000
set_option maxRecDepth 32000
open Klein.Column (group)
open Tiles.Atlas
open Fano (E0)
open scoped ComplexConjugate

structure System where
  A : Column.G → M
  identity : tr (A E0) = 3
  faithful : ∀ u ∈ group, u.sign = true → tr (A u) = 3 → u = E0
  action : ∀ u ∈ group, ∀ v ∈ group, u.sign = true → v.sign = true →
    A (u.times v) = mult (A u) (A v)
  determinant : ∀ u ∈ group, u.sign = true → det (A u) = 1
  inverse : ∀ u ∈ group, u.sign = true → cof (A u) = conj (tr (A u))

namespace System
variable (a : System) {g h : Column.G}
open Projective (times_mem)

theorem conjugate (hg : g ∈ group) (hh : h ∈ group) (sg : g.sign = true) (sh : h.sign = true)
    (v : witness g h = true) : tr (a.A h) = tr (a.A g) := by
  simp only [witness,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at v
  obtain ⟨⟨⟨⟨⟨⟨p,q⟩,u⟩,w⟩,d⟩,e⟩,f⟩ := v
  let y := Tiles.Atlas.rep (code g / 512)
  let z := Tiles.Atlas.rep (code g % 512)
  have my : y ∈ group := member ⟨_,p⟩
  have mz : z ∈ group := member ⟨_,q⟩
  have v₁ : mult (a.A y) (a.A z) = a.A E0 := (a.action y my z mz u w).symm.trans (congrArg a.A d)
  have v₂ : mult (a.A z) (a.A y) = a.A E0 := (a.action z mz y my w u).symm.trans (congrArg a.A e)
  have eq : mult (a.A h) (a.A y) = mult (a.A y) (a.A g) := by
    rw [← a.action h hh y my sh u,← a.action y my g hg u sg]
    exact congrArg a.A f

  have t₁ : mult (a.A h) (a.A E0) = a.A h := by
    rw [← a.action h hh E0 (by decide +kernel) sh (by decide)]
    have t : group.all (fun i => i.times E0 == i) = true := by decide +kernel
    rw [eq_of_beq (List.all_eq_true.mp t h hh)]
  have t₂ : mult (a.A E0) (a.A g) = a.A g := by
    rw [← a.action E0 (by decide +kernel) g hg (by decide) sg]
    have t : group.all (fun i => E0.times i == i) = true := by decide +kernel
    rw [eq_of_beq (List.all_eq_true.mp t g hg)]
  have assoc (A B C : M) : mult A (mult B C) = mult (mult A B) C := by
    funext i j
    simp [mult,Fin.sum_univ_three]
    ring
  calc
    _ = tr (mult (a.A h) (a.A E0)) := by rw [t₁]
    _ = tr (mult (a.A E0) (a.A g)) := by
      rw [← v₁,assoc,eq,rotate,assoc,v₂,v₁]
    _ = _ := by rw [t₂]

theorem squares (hg : g ∈ group) (sg : g.sign = true) :
    tr (a.A g)^2 - 2*conj (tr (a.A g)) = tr (a.A (square g)) := by
  rw [square,a.action g hg g hg sg sg,double,a.inverse g hg sg]

theorem involution (hg : g ∈ group) (sg : g.sign = true) (n : g ≠ E0) (d : square g = E0) :
    tr (a.A g) = -1 := two (by rw [a.squares hg sg,d,a.identity]) (fun h => n (a.faithful _ hg sg h))

theorem cubes (hg : g ∈ group) (sg : g.sign = true) (s : (square g).sign = true) :
    tr (a.A g)^3 - 3*tr (a.A g)*conj (tr (a.A g))+3 = tr (a.A (cube g)) := by
  rw [cube,square,a.action _ (times_mem g g hg hg) g hg s sg,a.action g hg g hg sg sg,
     triple,a.inverse g hg sg,a.determinant g hg sg,mul_one]
#print axioms conjugate
end System

end
end Klein.Stability.Symmetry.Canonical

