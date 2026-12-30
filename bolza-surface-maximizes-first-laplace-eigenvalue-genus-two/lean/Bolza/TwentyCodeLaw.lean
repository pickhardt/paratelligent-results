import TwentyPerm
import TwentyMatrices
import TwentyRaw

/-! # Equivariance of a field specified separately on each tile -/
namespace Bolza.Quasi.Mirrors
open MeasureTheory Lens
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 13000
attribute [local instance] Model.meas Model.finite
variable {m : Model} {g : TriangleCover m Triangle.P Triangle.Q}
    {d : ℕ} {M : Mat d}

theorem transform_run (M : Mat d) (w : Word) (v : Fin d → ℝ) :
    transform M w v = Flag.run M w v := by
  induction w <;> simp_all [transform,Flag.run]

theorem transform_step (rel : Relations (M 0) (M 1) (M 2)) (i : Letter)
    (k : Fin 96) (v : Fin d → ℝ) :
    transform M (Flag.word (Flag.perm i k)) v = M i (transform M (Flag.word k) v) := by
  rw [Flag.perm_apply,transform_run,transform_run]
  exact (Flag.act_step (g:=M) rel i k v).symm

def Painted (g : TriangleCover m Triangle.P Triangle.Q)
    (M : Mat d) (code : ℝ → ℝ → Fin d → ℝ) (u : Fin d → m.X → ℝ) : Prop :=
  ∀ k, ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q, ∀ j,
    u j (g.chart k z) = transform M (Flag.word k)
      (code (Triangle.unparam z).1 (Triangle.unparam z).2) j

variable {code : ℝ → ℝ → Fin d → ℝ} {u : Fin d → m.X → ℝ}
    (a : Painted g M code u)
    {p : Fin d → Lp ℝ 2 m.μ} (hu : ∀ i, (p i : m.X → ℝ) =ᵐ[m.μ] u i)
include a hu

theorem Painted.base : Base g.tiles p code := raw_base g p u hu code (a 0)

theorem Painted.equivariance
    (f : Frame m.μ) (step : ∀ i k z, f.g i (g.chart k z) = g.chart (Flag.perm i k) z)
    (meas : ∀ i, Measurable (M i)) (rel : Relations (M 0) (M 1) (M 2)) :
    Law f p M := by
  let t : Table g := ⟨f.g,Flag.perm,fun i k => Filter.Eventually.of_forall (step i k),
    Flag.word,Flag.reaches⟩
  have c : t.Compatible M := transform_step rel
  suffices b : t.OnTiles p M from t.law meas c b
  have v (k : Fin 96) : ∀ᵐ z ∂Triangle.area Triangle.P Triangle.Q, ∀ j,
      p j (g.chart k z) = transform M (Flag.word k)
      (code (Triangle.unparam z).1 (Triangle.unparam z).2) j := by
    have h : ∀ᵐ y ∂m.μ.restrict (g.tile k), ∀ j, p j y = u j y :=
      ae_restrict_of_ae (ae_all_iff.mpr hu)
    filter_upwards [(g.maps k).quasiMeasurePreserving.ae h,a k] with z r s j
    exact (r j).trans (s j)
  intro k
  filter_upwards [v k,v 0] with z r s j
  exact (r j).trans (congrArg (fun b => transform M (Flag.word k) b j) (funext s).symm)
#print axioms Painted.equivariance
#print axioms Painted.base
end
end Bolza.Quasi.Mirrors
