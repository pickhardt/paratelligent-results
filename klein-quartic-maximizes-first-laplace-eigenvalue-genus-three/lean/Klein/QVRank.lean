import QDSection
import QVFourier
import QVSheet

/-! Six complex Fourier moments evaluated over u = 1. -/
namespace Klein.Stability.Tiles.Triangulation.CyclicCover
open MeasureTheory Finset ComplexTest Symmetry.Canonical
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 27000
variable {S : Type} [TopologicalSpace S] [MeasurableSpace S]
  {μ : Measure S} {d : Trivialization μ}

def coefficient (H : Triple → ℂ) (w : ℂ) (j : Fin 7) (u : ℂ) :=
  moment H w j (root u) (third u (root u))

def samples (b : Disks d) (w : ℂ) : harmonicSpace d →ₗ[ℝ] (Fin 6 → ℂ) where
  toFun q j := coefficient (b.descend q) w j.castSucc 1
  map_add' p q := by
    funext j
    simp only [coefficient,moment,map_add,Pi.add_apply,add_div,sum_add_distrib]
  map_smul' c q := by
    funext j
    simp only [coefficient,moment,map_smul,Pi.smul_apply,RingHom.id_apply,smul_sum,
      Complex.real_smul,mul_div_assoc]

theorem rank (b : Disks d) (w : ℂ) (h : ∀ q, samples b w q = 0 → q=0) :
    FiniteDimensional ℝ (harmonicSpace d) ∧ Module.finrank ℝ (harmonicSpace d) ≤ 12 := by
  have inj : Function.Injective (samples b w) := by
    intro p q eq
    exact sub_eq_zero.mp (h (p-q) (by rw [map_sub,eq,sub_self]))
  letI := FiniteDimensional.of_injective (samples b w) inj
  refine ⟨inferInstance,?_⟩
  have e := LinearMap.finrank_le_finrank_of_injective inj
  have two : Module.finrank ℝ ℂ = 2 := by
    rw [Module.finrank_eq_card_basis Complex.basisOneI,Fintype.card_fin]
  rw [Module.finrank_pi_fintype] at e
  simpa [two] using e

#print axioms samples
#print axioms rank
end
end Klein.Stability.Tiles.Triangulation.CyclicCover
