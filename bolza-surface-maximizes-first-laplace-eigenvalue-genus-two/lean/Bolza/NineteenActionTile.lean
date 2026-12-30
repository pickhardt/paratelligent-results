import NineteenActionLp
import EighteenModesTiles

/-! # From polynomial registers to the tile norm

The closed triangular chart is only used away from a null set.
Orthogonality of the three coordinate matrices suffices on every tile,
irrespective of the word used to reach it. -/
namespace Bolza.Quasi.Mirrors
open MeasureTheory Lens
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
attribute [local instance] Model.meas Model.finite Model.normed Model.ips

abbrev line := volume.restrict (Set.Icc (0:ℝ) 1)
variable {m : Model} {d : ℕ}

def Base (a : Tiles m) (p : Fin d → Lp ℝ 2 m.μ) (code : ℝ → ℝ → Fin d → ℝ) : Prop :=
  ∀ᵐ x ∂line, ∀ᵐ y ∂line, ∀ i, p i (a.atPoint 0 x y) = code x y i

def Words (a : Tiles m) (f : Frame m.μ) : Prop :=
  ∃ w : Fin 96 → List (Fin 3), ∀ᵐ x ∂line, ∀ᵐ y ∂line, ∀ k,
    a.atPoint k x y = f.act (w k) (a.atPoint 0 x y)

def Orbit (a : Tiles m) (p : Fin d → Lp ℝ 2 m.μ) (M : Mat d)
    (code : ℝ → ℝ → Fin d → ℝ) : Prop :=
  ∀ᵐ x ∂line, ∀ᵐ y ∂line, ∀ k, ∃ w : List (Fin 3), ∀ i,
    p i (a.atPoint k x y) = transform M w (code x y) i

variable {a : Tiles m} {p : Fin d → Lp ℝ 2 m.μ} {M : Mat d} {code : ℝ → ℝ → Fin d → ℝ}

theorem tile {j : ℕ} (h : Orth M) (op : Orbit a p M code)
    (density : ∀ x y, Cub.trial.density j x y = 96 * a.density x y * ∑ i, (code x y i)^2) :
    Lens.TileCode a p j := by
  filter_upwards [op] with x hx
  filter_upwards [hx] with y hy
  have eq (k : Fin 96) : square (m:=m) p (a.atPoint k x y) = ∑ i, (code x y i)^2 := by
    obtain ⟨w,e⟩ := hy k
    unfold square
    simp only [Real.norm_eq_abs,sq_abs,e]
    exact transform_sq h w (code x y)
  exact ⟨fun k => (eq k).trans (eq 0).symm,by rw [density,eq]⟩

theorem fromBase (f : Frame m.μ)
    (preserve : ∀ {P : m.X → Prop}, (∀ᵐ z ∂m.μ, P z) →
      ∀ᵐ x ∂line, ∀ᵐ y ∂line, P (a.atPoint 0 x y))
    (words : Words a f) (h : Law f p M) (base : Base a p code) : Orbit a p M code := by
  obtain ⟨w,g⟩ := words
  have laws := preserve (ae_all_iff.mpr fun k => h.word (w k))
  filter_upwards [g,laws,base] with x gx hx bx
  filter_upwards [gx,hx,bx] with y gy hy by'
  intro k
  refine ⟨w k,?_⟩
  intro i
  rw [gy k,hy k i]
  exact congrArg (fun v => transform M (w k) v i) (funext by')

#print axioms tile
#print axioms fromBase
end
end Bolza.Quasi.Mirrors
