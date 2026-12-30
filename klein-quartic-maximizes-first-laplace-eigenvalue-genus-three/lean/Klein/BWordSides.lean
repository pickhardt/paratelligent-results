import BWordBank
/-! An axis crossing all the way through both sides of its translate
would meet all four pairs of sides of the original lifted curves. -/
namespace Klein.Pants.Weave.Paving
open Primitive Primitive.Lifted Darts Darts.Project Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 35000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
    {a : Anchored D} {i j k : ℕ} {J : Frames a} {g : D.Γ}

namespace Frames

theorem tangentLine (J : Frames a) (i : ℕ) (r : ℝ) :
    ∃ u : Space, ∀ t : ℝ, a.coding.lifted i (r+t) =
      cosh t • a.coding.lifted i r + sinh t • u := by
  let F := J.F (C.path i 0)
  let v := C.tangent i 0
  refine ⟨F.L (sinh r,cosh r*v.1,cosh r*v.2),fun t => ?_⟩
  rw [J.lift,J.lift]
  change F.L (ray (r+t) v) = cosh t • F.L (ray r v) + _
  rw [←map_smul,←map_smul,←map_add]
  congr 1
  ext <;> simp [ray,cosh_add,sinh_add] <;> ring

namespace Bank
variable (B : J.Bank i k)
include B
theorem missing (g : D.Γ) :
    ¬ Function.Surjective (fun t => J.height i ((J.T g).L (a.coding.lifted i t))) := by
  intro all
  obtain ⟨b,c,h⟩ := B.avoids g
  let s (v : Bool) := if v then B.width+1 else -B.width-1
  have ready (v : Bool) (p) (hp : upper p) (e : J.height i p = s v) : B.side p = v := by
    apply B.far p hp v
    rw [e]
    cases v <;> simp [s]
  obtain ⟨d,e,pos,z⟩ := J.level i (s b)
  obtain ⟨t,ht⟩ := all ((s c - J.height i ((J.T g).L e))/d)
  have u := (z t).1
  apply h _ u (ready b _ u (z t).2)
  apply ready c _ (((J.T g).time _).mpr u)
  rw [map_add,map_smul,map_add,map_smul,smul_eq_mul]
  dsimp only at ht
  rw [ht,mul_div_cancel₀ _ pos.ne',sub_add_cancel]

theorem preserves {r s : ℝ}
    (e : (J.T g).L (a.coding.lifted i r) = a.coding.lifted i s) (t : ℝ) :
    ∃ u, (J.T g).L (a.coding.lifted i t) = a.coding.lifted i u := by
  obtain ⟨v,h⟩ := J.tangentLine i r
  have z : J.height i (a.coding.lifted i s) = 0 := by
    rw [J.lift]
    simp [height,det,ray]
    ring
  have f (x : ℝ) : J.height i ((J.T g).L (a.coding.lifted i (r+x))) =
      sinh x * J.height i ((J.T g).L v) := by
    rw [h,map_add,map_smul,e,map_smul,map_add,map_smul,map_smul,z]
    simp
  have u : J.height i ((J.T g).L v) = 0 := by
    by_contra n
    apply B.missing g
    intro y
    refine ⟨r + arsinh (y / J.height i ((J.T g).L v)),?_⟩
    dsimp only
    rw [f,sinh_arsinh,div_mul_cancel₀ _ n]
  apply J.on_line i (((J.T g).time _).mpr (a.coding.plane i t))
  simpa only [add_sub_cancel,u,mul_zero] using f (t-r)
#print axioms preserves
end Bank
end Frames
end
end Klein.Pants.Weave.Paving

