import PeriodRiseCycles
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Reading cohomology coordinates from four periods. Once the four
vectors of reference periods are independent, a linear coordinate map
exists and automatically kills the two exact differentials. -/
namespace Bolza.PC.Cycle
noncomputable section
variable (γ : Fin 4 → Cycle)

def reference (i : Fin 4) (v : Fin 4) := (γ v).period i.val 0
def Independent := LinearIndependent ℂ (reference γ)

variable (ind : Independent γ)
def periodBasis (ind : Independent γ) : Basis (Fin 4) ℂ (Fin 4 → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank (b := reference γ) ind (by
    rw [Module.finrank_pi])

def readPeriod (ind : Independent γ) (h : ℕ) : (Fin 4 → ℂ) →ₗ[ℂ] ℂ :=
  if hh : h < 4 then (periodBasis γ ind).coord ⟨h,hh⟩ else 0

theorem read_reference (i h : ℕ) (hi : i < 4) (hh : h < 4) :
    readPeriod γ ind h (fun v => (γ v).period i 0) = if h = i then 1 else 0 := by
  have key : (fun v => (γ v).period i 0) = periodBasis γ ind ⟨i,hi⟩ := by
    unfold periodBasis
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
    rfl
  rw [key, readPeriod, dif_pos hh, Basis.coord_apply, Basis.repr_self_apply]
  simp only [Fin.mk.injEq,eq_comm]

def coordinate (ind : Independent γ) : ClassCoordinates where
  A := fun k n h => readPeriod γ ind h fun v => (γ v).period k n
  exactness := by
    intro a k n b l r e h
    have pair : a • (fun v => (γ v).period k n) = b • (fun v => (γ v).period l r) :=
      funext fun v => (γ v).exactness e
    have id := congrArg (readPeriod γ ind h) pair
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul] at id
    exact id
  unit := read_reference γ ind

theorem read_coordinate (k : ℤ) (n h : ℕ) :
    (coordinate γ ind).A k n h = readPeriod γ ind h (fun v => (γ v).period k n) := rfl

#print axioms coordinate
#print axioms read_coordinate
end
end Bolza.PC.Cycle
