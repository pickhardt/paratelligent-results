import XCodeTrace
import XSelect

/-! # Orthogonal restriction to the chosen banks
Both components of each vector trace are multiplied by the same
bank indicator. The inner product then integrates the complex
matrix entry over precisely the indicated part of the edge. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Finset
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 38000

section
variable {s : Set Sides} (h : MeasurableSet s)

private def cut (x : Lp ℂ 2 ν) : Lp ℂ 2 ν := ((Lp.memLp x).indicator h).toLp _

private theorem cut_ae (x : Lp ℂ 2 ν) : ⇑(cut h x) =ᵐ[ν] s.indicator x :=
  ((Lp.memLp x).indicator h).coeFn_toLp

private theorem cut_add (x y : Lp ℂ 2 ν) : cut h (x+y) = cut h x + cut h y := by
  apply Lp.ext
  filter_upwards [cut_ae h (x+y), Lp.coeFn_add (cut h x) (cut h y), cut_ae h x,
    cut_ae h y,Lp.coeFn_add x y] with p e f a b c
  rw [e,f,Pi.add_apply,a,b]
  by_cases hp : p ∈ s
  · simp only [Set.indicator_of_mem hp,c,Pi.add_apply]
  · simp [hp]

private theorem cut_smul (a : ℝ) (x : Lp ℂ 2 ν) : cut h (a • x) = a • cut h x := by
  apply Lp.ext
  filter_upwards [cut_ae h (a • x), Lp.coeFn_smul a (cut h x), cut_ae h x,
    Lp.coeFn_smul a x] with p e f b c
  rw [e,f,Pi.smul_apply,b]
  by_cases hp : p ∈ s
  · simp only [Set.indicator_of_mem hp,c,Pi.smul_apply]
  · simp [hp]

private theorem sq_int (x : Lp ℂ 2 ν) : Integrable (fun p => ‖x p‖^2) ν := by
  simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜:=ℝ) x x

private theorem sq_eq (x : Lp ℂ 2 ν) : ‖x‖^2 = ∫ p, ‖x p‖^2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private theorem cut_sq (x : Lp ℂ 2 ν) : ‖cut h x‖^2 = ∫ p in s, ‖x p‖^2 ∂ν := by
  rw [sq_eq,← integral_indicator h]
  apply integral_congr_ae
  filter_upwards [cut_ae h x] with p e
  by_cases hp : p ∈ s <;> simp [hp,e]

private theorem cut_inner (x y : Lp ℂ 2 ν) :
    ⟪cut h x,cut h y⟫_ℂ = ∫ p in s, y p * conj (x p) ∂ν := by
  rw [L2.inner_def,← integral_indicator h]
  apply integral_congr_ae
  filter_upwards [cut_ae h x,cut_ae h y] with p e f
  by_cases hp : p ∈ s <;> simp [hp,e,f,RCLike.inner_apply]
end

def restrictBlock (U : Bool → Set Sides) (m : ∀ r, MeasurableSet (U r)) :
    Bundle →ₗ[ℝ] Bundle where
  toFun x := (WithLp.equiv 2 _).symm fun n => (WithLp.equiv 2 _).symm fun i =>
    (WithLp.equiv 2 _).symm fun r => cut (m r) (x n i r)
  map_add' x y := by
    refine PiLp.ext fun n => PiLp.ext fun i => PiLp.ext fun r => ?_
    exact cut_add (m r) (x n i r) (y n i r)
  map_smul' a x := by
    refine PiLp.ext fun n => PiLp.ext fun i => PiLp.ext fun r => ?_
    exact cut_smul (m r) a (x n i r)

def keepBlock := restrictBlock (fun r => {p | selected r p}) selected_measurable
def dropBlock := restrictBlock (fun r => {p | selected r p}ᶜ) (fun r => (selected_measurable r).compl)

theorem restrict_sq (x : Bundle) : ‖x‖^2 = ‖keepBlock x‖^2 + ‖dropBlock x‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2,←sum_add_distrib]
  refine sum_congr rfl fun n _ => sum_congr rfl fun i _ => sum_congr rfl fun r _ => ?_
  change ‖x n i r‖^2 = ‖cut (selected_measurable r) (x n i r)‖^2 +
    ‖cut (selected_measurable r).compl (x n i r)‖^2
  rw [cut_sq,cut_sq,sq_eq,integral_add_compl (selected_measurable r) (sq_int _)]

theorem restrict_inner (x y : Bundle) (n m : Bool) (i j : Fin 8) :
    ⟪keepBlock x m j,keepBlock y n i⟫_ℂ =
      ∑ r : Bool, ∫ p in {p | selected r p}, y n i r p * conj (x m j r p) ∂ν := by
  rw [PiLp.inner_apply]
  exact sum_congr rfl fun r _ => cut_inner (selected_measurable r) (x m j r) (y n i r)

theorem inner_integrable (x y : Bundle) (n m : Bool) (i j : Fin 8) (r : Bool) :
    Integrable (fun p => y n i r p * conj (x m j r p)) ν := by
  simpa only [RCLike.inner_apply] using L2.integrable_inner (𝕜:=ℂ) (x m j r) (y n i r)

private theorem dir_int (x : Bundle) (n r : Bool) :
    Integrable (fun p => ∑ i : Fin 8, ‖x n i r p‖^2) ν :=
  integrable_finset_sum _ (f:=fun i p => ‖x n i r p‖^2) (fun i _ => sq_int (x n i r))

theorem energy_integrable (x : Bundle) (r : Bool) :
    Integrable (fun p => (∑ i : Fin 8, ‖x false i r p‖^2) +
      ∑ i : Fin 8, ‖x true i r p‖^2) ν :=
  (dir_int x false r).add (dir_int x true r)

private theorem dir_energy (x : Bundle) (n : Bool) :
    (∑ i : Fin 8, ‖keepBlock x n i‖^2) =
    ∑ r : Bool, ∫ p in {p | selected r p}, (∑ i : Fin 8, ‖x n i r p‖^2) ∂ν := by
  simp only [PiLp.norm_sq_eq_of_L2]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  rw [integral_finset_sum _ (f:=fun i p => ‖x n i r p‖^2) (fun i _ => (sq_int (x n i r)).integrableOn)]
  exact sum_congr rfl fun i _ => cut_sq (selected_measurable r) (x n i r)

theorem restrict_energy (x : Bundle) : ‖keepBlock x‖^2 =
    ∑ r : Bool, ∫ p in {p | selected r p}, ((∑ i : Fin 8, ‖x false i r p‖^2) +
      ∑ i : Fin 8, ‖x true i r p‖^2) ∂ν := by
  rw [MirrorCut.decode,dir_energy,dir_energy,←sum_add_distrib]
  exact sum_congr rfl fun r _ =>
    (integral_add (dir_int x false r).integrableOn (dir_int x true r).integrableOn).symm

#print axioms restrict_sq
#print axioms restrict_inner
#print axioms restrict_energy
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
