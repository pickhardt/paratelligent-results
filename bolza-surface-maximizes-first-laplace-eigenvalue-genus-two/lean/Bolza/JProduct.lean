import JBasic

/-! # Linearity and product rules in the holomorphic frame -/
namespace Bolza.Crossing.DiskOps
open MeasureTheory Poincare Poincare.Center Complex Metric Filter Topology
open scoped ContDiff ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 14000
variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X} {c : Tube.Centered p}
  {n m : ℕ} {f g : X → ℂ} {k : WithTop ℕ∞}

theorem local_add (c : Tube.Centered p) (n : ℕ) (f g : X → ℂ) (x : X) :
    localF c n (f+g) x = fun z => localF c n f x z + localF c n g x z := by
  funext z
  simp [localF,mul_add]

theorem local_scale (c : Tube.Centered p) (n : ℕ) (f : X → ℂ) (x : X) (r : ℝ) :
    localF c n (r • f) x = fun z => (r:ℂ) * localF c n f x z := by
  funext z
  simp only [localF,Pi.smul_apply,Complex.real_smul]
  ring

theorem local_mul (c : Tube.Centered p) (n m : ℕ) (f g : X → ℂ) (x : X) :
    localF c (n+m) (f*g) x = fun z => localF c n f x z * localF c m g x z := by
  funext z
  simp only [localF,Pi.mul_apply,pow_add]
  ring

theorem Reg.sum (hf : Reg c k n f) (hg : Reg c k n g) : Reg c k n (f+g) := by
  intro x
  rw [local_add]
  exact (hf x).add (hg x)

theorem Reg.scale (hf : Reg c k n f) (r : ℝ) : Reg c k n (r • f) := by
  intro x
  rw [local_scale]
  exact contDiffAt_const.mul (hf x)

theorem Reg.prod (hf : Reg c k n f) (hg : Reg c k m g) : Reg c k (n+m) (f*g) := by
  intro x
  rw [local_mul]
  exact (hf x).mul (hg x)

theorem Reg.c1 (hf : Reg c ∞ n f) : Reg c 1 n f := fun x => (hf x).of_le (by simp)
theorem Reg.c2 (hf : Reg c ∞ n f) : Reg c 2 n f := fun x => (hf x).of_le (by exact WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))

theorem L_add (hf : Reg c 1 n f) (hg : Reg c 1 n g) :
    L c n (f+g) = L c n f + L c n g := by
  funext x
  simp only [L,local_add,Pi.add_apply,D,fderiv_add ((hf x).differentiableAt le_rfl)
    ((hg x).differentiableAt le_rfl),ContinuousLinearMap.add_apply]
  ring

theorem L_scale (hf : Reg c 1 n f) (r : ℝ) : L c n (r • f) = r • L c n f := by
  funext x
  rw [L,local_scale,D_mul _ (differentiableAt_const _) ((hf x).differentiableAt le_rfl),
    D_const,Pi.smul_apply,Complex.real_smul,L]
  ring

theorem R_scale (hf : Reg c 1 n f) (r : ℝ) : R c n (r • f) = r • R c n f := by
  funext x
  rw [R,local_scale,D_mul _ (differentiableAt_const _) ((hf x).differentiableAt le_rfl),
    D_const,Pi.smul_apply,Complex.real_smul,R]
  ring

theorem R_mul (hf : Reg c 1 n f) (hg : Reg c 1 m g) :
    R c (n+m) (f*g) = R c n f * g + f * R c m g := by
  funext x
  rw [R,local_mul,D_mul _ ((hf x).differentiableAt le_rfl) ((hg x).differentiableAt le_rfl),
    origin,origin,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,R,R]
  ring

theorem L_mul (hf : Reg c 1 n f) (hg : Reg c 1 m g) :
    L c (n+m) (f*g) = L c n f * g + f * L c m g := by
  funext x
  rw [L,local_mul,D_mul _ ((hf x).differentiableAt le_rfl) ((hg x).differentiableAt le_rfl),
    origin,origin,Pi.add_apply,Pi.mul_apply,Pi.mul_apply,L,L]
  ring

#print axioms R_mul
#print axioms L_mul
end
end Bolza.Crossing.DiskOps
