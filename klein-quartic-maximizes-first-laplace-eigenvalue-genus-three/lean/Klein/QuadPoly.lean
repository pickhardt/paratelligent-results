import Mathlib.Data.Real.Basic
namespace Klein.Quad
noncomputable def ev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a::p, x => a + x * ev p x
end Klein.Quad
