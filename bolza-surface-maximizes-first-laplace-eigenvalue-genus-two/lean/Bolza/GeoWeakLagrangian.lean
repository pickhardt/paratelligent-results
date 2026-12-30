import PeriodHodgeRiemann
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The normalized wedge pairing identifies a two-dimensional isotropic
subspace of the four-dimensional cohomology with its annihilator. -/
namespace Bolza.PeriodHodge
noncomputable section
set_option maxHeartbeats 1100000

theorem omega_injective : Function.Injective omega := by
  intro x y e
  apply Prod.ext
  · funext i
    have h := LinearMap.congr_fun e (0,Pi.single i 1)
    fin_cases i <;> simpa [omega,Pi.single_apply] using h
  · funext i
    have h := LinearMap.congr_fun e (Pi.single i 1,0)
    fin_cases i <;> simpa [omega,Pi.single_apply] using h

theorem lagrangian {L : Plane} (hr : Module.finrank ℂ L = 2) (hi : PC.CupIsotropic L) :
    L.map omega = L.dualAnnihilator := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨x,hx,rfl⟩
    exact (L.mem_dualAnnihilator _).mpr (fun y hy => sub_eq_zero.mpr (hi x hx y hy))
  · have dim : Module.finrank ℂ Cohom = 4 := by
      simp [Cohom,Pair,Module.finrank_prod]
    have hn := Subspace.finrank_add_finrank_dualAnnihilator_eq L
    rw [← (L.equivMapOfInjective omega omega_injective).finrank_eq]
    rw [hr,dim] at hn
    rw [hr]
    exact (Nat.add_left_cancel (show 2 + 2 = 2 + _ from hn.symm))

theorem mem_of_orthogonal {L : Plane} (hr : Module.finrank ℂ L = 2)
    (hi : PC.CupIsotropic L) {x : Cohom} (h : ∀ y ∈ L, omega x y = 0) : x ∈ L := by
  have hx := (L.mem_dualAnnihilator (omega x)).mpr h
  rw [← lagrangian hr hi] at hx
  obtain ⟨y,hy,eq⟩ := hx
  exact omega_injective eq ▸ hy

theorem orthogonal_of_real {L : Plane} {x : Cohom} (h : ∀ y ∈ L, (omega x y).re = 0) :
    ∀ y ∈ L, omega x y = 0 := by
  intro y hy
  have e := h _ (L.smul_mem Complex.I hy)
  rw [map_smul,smul_eq_mul,Complex.mul_re,Complex.I_re,Complex.I_im] at e
  exact Complex.ext (h y hy) (by simpa using e)

theorem mem_of_real_orthogonal {L : Plane} (hr : Module.finrank ℂ L = 2)
    (hi : PC.CupIsotropic L) {x : Cohom} (h : ∀ y ∈ L, (omega x y).re = 0) : x ∈ L :=
  mem_of_orthogonal hr hi (orthogonal_of_real h)

#print axioms mem_of_real_orthogonal
end
end Bolza.PeriodHodge
