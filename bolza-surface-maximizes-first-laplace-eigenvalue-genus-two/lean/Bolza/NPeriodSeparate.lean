import NPeriodPlane

/-! # Integral cycles are detected by the two elementary periods -/
namespace Bolza.Geo.Paths.Pairing
open PeriodHodge
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 19000
variable {P : Quintic} {b : Paths P} (h : b.Pairing)
include h

theorem annihilator : b.plane.map cross = b.plane.dualAnnihilator := by
  have iso := b.isotropic fun f g a c => (h _ _ a c).isotropic
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x,hx,rfl⟩
    exact (b.plane.mem_dualAnnihilator _).mpr (fun y hy => iso x hx y hy)
  · rw [← (b.plane.equivMapOfInjective cross cross_injective).finrank_eq]
    have hn := Subspace.finrank_add_finrank_dualAnnihilator_eq b.plane
    rw [h.rank,show Module.finrank ℂ Ambient = 4 by simp [Ambient]] at hn
    rw [h.rank]
    have nn : 2 + Module.finrank ℂ b.plane.dualAnnihilator = 4 := hn
    exact Nat.add_left_cancel (n:=2) (show 2 + 2 = 2 + Module.finrank ℂ b.plane.dualAnnihilator from nn.symm)

theorem integral_separate (w v : Lattice)
    (test : ∀ a c : ℂ, let z := b.period (fun x => a+c*x)
      (∑ i, (w i : ℂ) * z i) = ∑ i, (v i : ℂ) * z i) : w = v := by
  let u := w - v
  let r : Ambient := ![(u 2:ℂ), (u 3:ℂ), -(u 0:ℂ), -(u 1:ℂ)]
  have mem : cross r ∈ b.plane.dualAnnihilator := by
    apply (b.plane.mem_dualAnnihilator _).mpr
    intro z hz
    rw [← h.columns_eq] at hz
    obtain ⟨f,rfl⟩ := hz
    have a := test (f 0) (f 1)
    change (∑ i, (w i : ℂ) * b.columns f i) = ∑ i, (v i : ℂ) * b.columns f i at a
    simp only [Fin.sum_univ_four] at a
    simp [cross,r,u]
    linear_combination a
  rw [← h.annihilator] at mem
  obtain ⟨y,hy,eq⟩ := mem
  have mr : r ∈ b.plane := (cross_injective eq) ▸ hy
  have e : r = 0 := by
    by_contra n
    have a := h.strict mr n
    have real : bar r = r := by
      funext i
      fin_cases i <;> simp [bar,r]
    rw [real,b.isotropic (fun f g hf hg => (h _ _ hf hg).isotropic) r mr r mr] at a
    simp at a
  have uz : u = 0 := by
    have a := congrFun e 0
    have c := congrFun e 1
    have d := congrFun e 2
    have f := congrFun e 3
    simp [r] at a c d f
    funext i
    fin_cases i
    · exact d
    · exact f
    · exact a
    · exact c
  exact sub_eq_zero.mp uz

#print axioms integral_separate
end
end Bolza.Geo.Paths.Pairing
