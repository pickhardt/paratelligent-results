import PeriodArcReference

/-! Recover the reference marking from the periods of the two monic
holomorphic forms in any integral symplectic basis. The four auxiliary
circles need only be independent over the complex numbers. -/
namespace Bolza.Geo
open PC PeriodHodge
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

abbrev Curves := Fin 4 → Lattice

def evaluate (γ : Curves) : Ambient →ₗ[ℂ] Ambient where
  toFun x i := ∑ k : Fin 4, (γ i k : ℂ) * x k
  map_add' x y := by funext i; simp [mul_add,Finset.sum_add_distrib]
  map_smul' r x := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

def bar (v : Ambient) : Ambient := fun i => conj (v i)

theorem eval_bar (γ : Curves) (v : Ambient) : evaluate γ (bar v) = bar (evaluate γ v) := by
  funext i
  simp [evaluate,bar]

/-- The only cycle input here is the integration of the two holomorphic
forms on known homology classes. -/
structure Reference where
  γ : Curves
  raw : Fin 2 → Ambient
  values : ∀ (j : Fin 2) (i : Fin 4), evaluate γ (raw j) i = (circles i).period j.val 0

namespace Reference
variable (r : Reference)

def expand (a : Fin 2 → Ambient) : PeriodHodge.Pair →ₗ[ℂ] Ambient where
  toFun x := x 0 • a 0 + x 1 • a 1
  map_add' x y := by simp only [Pi.add_apply,add_smul]; abel
  map_smul' s x := by simp [mul_smul,smul_add]

def synthesis : Cohom →ₗ[ℂ] Ambient :=
  Fixed.scale⁻¹ • (((expand r.raw).comp (LinearMap.fst ℂ PeriodHodge.Pair PeriodHodge.Pair)) +
    ((expand (bar ∘ r.raw)).comp (LinearMap.snd ℂ PeriodHodge.Pair PeriodHodge.Pair)))

theorem synth (x : Cohom) : r.synthesis x =
    Fixed.scale⁻¹ • (x.1 0 • r.raw 0 + x.1 1 • r.raw 1 +
      (x.2 0 • bar (r.raw 0) + x.2 1 • bar (r.raw 1))) := rfl

theorem readings (x : Cohom) : evaluate r.γ (r.synthesis x) = Fixed.periods x := by
  rw [r.synth, map_smul,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,
    eval_bar,eval_bar]
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,bar,r.values,Fixed.periods,
    LinearMap.coe_mk, AddHom.coe_mk]
  change _ = (x.1 0 * (circles i).period (↑(0:Fin 2).val) 0 +
    x.1 1 * (circles i).period (↑(1:Fin 2).val) 0 +
    x.2 0 * conj ((circles i).period (↑(0:Fin 2).val) 0) +
    x.2 1 * conj ((circles i).period (↑(1:Fin 2).val) 0)) / Fixed.scale
  ring

theorem injective : Function.Injective r.synthesis := by
  intro x y e
  apply Fixed.bijective.1
  rw [← r.readings,← r.readings,e]

def marking : Ambient ≃ₗ[ℂ] Cohom :=
  (LinearMap.linearEquivOfInjective r.synthesis r.injective (by
    simp [Ambient,Cohom,PeriodHodge.Pair,Module.finrank_prod,Module.finrank_pi])).symm

theorem undo (v : Ambient) : r.synthesis (r.marking v) = v := r.marking.symm_apply_apply v

theorem compare (v : Ambient) : Fixed.periods (r.marking v) = evaluate r.γ v := by
  rw [← r.readings, r.undo]

theorem raw_read (j : Fin 2) :
    r.marking (r.raw j) = (Pi.single j Fixed.scale,0) := by
  apply Fixed.bijective.1
  rw [r.compare]
  apply Eq.trans _ (Fixed.reference round_nonzero ⟨j.val,by omega⟩).symm
    |>.trans (by fin_cases j <;> rfl)
  exact funext (r.values j)

#print axioms marking
#print axioms compare
#print axioms raw_read
end Reference
end
end Bolza.Geo
