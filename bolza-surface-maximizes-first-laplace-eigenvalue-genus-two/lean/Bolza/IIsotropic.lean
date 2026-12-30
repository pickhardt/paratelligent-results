import GeoSymplectic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A maximal isotropic subspace in the marked four-dimensional space. -/
namespace Bolza.Geo
open PeriodHodge
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000

theorem cross_injective : Function.Injective cross := by
  intro x y e
  have h (j : Fin 4) := LinearMap.congr_fun e (Pi.single j 1)
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  simp [cross,Pi.single_apply] at a b c d
  funext j
  fin_cases j
  · exact c
  · exact d
  · exact a
  · exact b

theorem rank_at_most_two (L : Submodule ℂ Ambient)
    (h : ∀ x ∈ L, ∀ y ∈ L, cross x y = 0) : Module.finrank ℂ L ≤ 2 := by
  have inc : L.map cross ≤ L.dualAnnihilator := by
    rintro _ ⟨x,hx,rfl⟩
    exact (L.mem_dualAnnihilator _).mpr (fun y hy => h x hx y hy)
  have le := Submodule.finrank_mono inc
  rw [← (L.equivMapOfInjective cross cross_injective).finrank_eq] at le
  have hn := Subspace.finrank_add_finrank_dualAnnihilator_eq L
  rw [show Module.finrank ℂ Ambient = 4 by simp [Ambient]] at hn
  have le' : Module.finrank ℂ L ≤ Module.finrank ℂ L.dualAnnihilator := le
  have hn' : Module.finrank ℂ L + Module.finrank ℂ L.dualAnnihilator = 4 := hn
  omega

theorem rank_at_least_two (L : Submodule ℂ Ambient)
    (m : (Fin 2 → ℂ) →ₗ[ℂ] Ambient)
    (inc : ∀ w, m w ∈ L) (ker : ∀ w, m w = 0 → w = 0) :
    2 ≤ Module.finrank ℂ L := by
  have inj : Function.Injective m := by
    intro v w e
    exact sub_eq_zero.mp (ker _ (by rw [map_sub,e,sub_self]))
  have le : LinearMap.range m ≤ L := by rintro _ ⟨w,rfl⟩; exact inc w
  have k := Submodule.finrank_mono le
  rw [LinearMap.finrank_range_of_inj inj] at k
  simpa using k

#print axioms rank_at_most_two
#print axioms rank_at_least_two
end
end Bolza.Geo
