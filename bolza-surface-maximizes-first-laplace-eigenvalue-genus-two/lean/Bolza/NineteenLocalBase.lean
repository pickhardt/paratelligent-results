import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Scalar two-jets in a centered orthonormal chart

Only the value, gradient and negative trace of the second differential
enter the formula for a product. -/
namespace Bolza.Quasi.Lens
open scoped InnerProductSpace
open Filter Topology
noncomputable section

structure Jet where
  v : ℝ
  g : ℂ
  l : ℝ

def Jet.add (j k : Jet) : Jet := ⟨j.v+k.v,j.g+k.g,j.l+k.l⟩
def Jet.mul (j k : Jet) : Jet :=
  ⟨j.v*k.v,j.v • k.g+k.v • j.g,j.v*k.l+k.v*j.l-2*⟪j.g,k.g⟫_ℝ⟩

structure Evaluator (jets : (ℂ → ℝ) → Jet → Prop) : Prop where
  add : ∀ {f h j k}, jets f j → jets h k → jets (fun z => f z + h z) (j.add k)
  mul : ∀ {f h j k}, jets f j → jets h k → jets (fun z => f z * h z) (j.mul k)
  unique : ∀ {f j k}, jets f j → jets f k → j = k
  value : ∀ {f j}, jets f j → f 0 = j.v
  congr : ∀ {f h j}, f =ᶠ[𝓝 0] h → jets f j → jets h j

end
end Bolza.Quasi.Lens
