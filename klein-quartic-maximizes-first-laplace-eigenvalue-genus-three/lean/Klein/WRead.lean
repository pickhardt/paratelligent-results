import WSum
import WComponents

/-! A scalar realization of the interior and boundary norms. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 32000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def normData {S : Type} [MeasurableSpace S] (m : Measure S) (f : S → ℝ) (r : ℝ) :=
  Integrable f m ∧ (∫ x, f x ∂m) = r

def tensorSq (v : Bool → Bool → ℝ) :=
  (v false false ^ 2 + v false true ^ 2) + (v true false ^ 2 + v true true ^ 2)

structure ScalarRead (d : Domain H μ ν) where
  value : H →ₗ[ℝ] Faces → ℝ
  dx : H →ₗ[ℝ] Faces → ℝ
  dy : H →ₗ[ℝ] Faces → ℝ
  hess : H →ₗ[ℝ] Faces → Bool → Bool → ℝ
  repr : H →ₗ[ℝ] Faces → ℝ
  read : H →ₗ[ℝ] Sides → ℝ
  isometry : ∀ z, normData μ (fun x => repr z x ^ 2) (‖z‖^2)
  inclusion : ∀ z, ∀ᵐ x ∂μ, repr (d.u z) x = value z x
  energy : ∀ z, normData μ (fun x => dx z x ^ 2 + dy z x ^ 2) (‖d.d z‖^2)
  second : ∀ z, normData μ (fun x => tensorSq (hess z x)) (‖d.dd z‖^2)
  laplace : ∀ z, ∀ᵐ x ∂μ, repr (d.lap z) x = -hess z x false false - hess z x true true
  edgeNorm : ∀ z, normData ν (fun p => read z p ^ 2) (‖z‖^2)

def joinFields {S : Type} (f : H →ₗ[ℝ] S → ℝ) : ColumnSpace H →ₗ[ℝ] S → Vec where
  toFun z x := assemble (fun j => f (z j) x)
  map_add' z w := by
    funext x
    simp only [PiLp.add_apply,map_add,Pi.add_apply]
    exact assemble.map_add (fun j => f (z j) x) (fun j => f (w j) x)
  map_smul' r z := by
    funext x
    simp only [PiLp.smul_apply,map_smul,Pi.smul_apply,RingHom.id_apply]
    exact assemble.map_smul r (fun j => f (z j) x)

theorem assemble_ext {x y : Vec} (h : ∀ j, takeCoord j x = takeCoord j y) : x = y := by
  simpa only [assemble_take] using congrArg assemble (funext h)

theorem take_join {S : Type} (f : H →ₗ[ℝ] S → ℝ) (z : ColumnSpace H) (x : S) (j : Fin 16) :
    takeCoord j (joinFields f z x) = f (z j) x := take_assemble j _

theorem join_data {S : Type} [MeasurableSpace S] {m : Measure S}
    {f : Fin 16 → S → ℝ} {r : Fin 16 → ℝ} (h : ∀ j, normData m (f j) (r j))
    {u : S → ℝ} (e : ∀ x, u x = ∑ j, f j x) :
    normData m u (∑ j, r j) := by
  rw [funext e]
  exact ⟨integrable_finset_sum _ (f:=f) (fun j _ => (h j).1), by
    rw [integral_finset_sum _ (f:=f) (fun j _ => (h j).1)]
    exact Finset.sum_congr rfl (fun j _ => (h j).2)⟩

theorem join_norm {S : Type} [MeasurableSpace S] {m : Measure S}
    {f : H →ₗ[ℝ] S → ℝ} (h : ∀ z, normData m (fun x => f z x ^ 2) (‖z‖^2))
    (z : ColumnSpace H) : normData m (fun x => ‖joinFields f z x‖^2) (‖z‖^2) := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact join_data (fun j => h (z j)) (fun x => assemble_norm _)

#print axioms join_norm
end
end Klein.Stability.Tiles.Triangulation.Standard
