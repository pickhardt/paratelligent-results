import EighteenModesMirror

/-! # The Green identity and the 96 copies of a triangular tile

This formulation needs no coefficient equations on the spectral
sequences and no integrated norms or bounds for the columns. -/
namespace Bolza.Quasi.Lens
open Radial MeasureTheory
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
attribute [local instance] Model.meas Model.finite Model.normed Model.ips

/-- The graph of the positive Laplacian. Only the symmetric Green
identity and its action on the eigenbasis are needed. -/
structure Laplace (m : Model) (lam : ℕ → ℝ) where
  graph : Submodule ℝ (m.H × m.H)
  green : ∀ f F g G, (f,F) ∈ graph → (g,G) ∈ graph → ⟪f,G⟫_ℝ = ⟪F,g⟫_ℝ
  eigen : ∀ k, (m.basis.fn k,lam k • m.basis.fn k) ∈ graph

/-- Pullback of the area integral across the 96 open triangles.
The density here is for one triangle. -/
structure Tiles (m : Model) where
  atPoint : Fin 96 → ℝ → ℝ → m.X
  density : ℝ → ℝ → ℝ
  transfer : ∀ g : m.X → ℝ, Integrable g m.μ →
    (∫ z, g z ∂m.μ) = ∫ x in Set.Icc (0:ℝ) 1, ∫ y in Set.Icc (0:ℝ) 1,
      density x y * ∑ k, g (atPoint k x y)

def square {m : Model} {d : ℕ} (p : Fin d → Lp ℝ 2 m.μ) (z : m.X) :=
  ∑ i, ‖p i z‖^2

/-- The pointwise symmetry and identification of the finite straight-line
program on a single open triangle. Values on seams are immaterial. -/
def TileCode {m : Model} {d : ℕ} (a : Tiles m) (p : Fin d → Lp ℝ 2 m.μ) (j : ℕ) :=
  ∀ᵐ x ∂volume.restrict (Set.Icc (0:ℝ) 1), ∀ᵐ y ∂volume.restrict (Set.Icc (0:ℝ) 1),
    (∀ k, square (m:=m) p (a.atPoint k x y) = square (m:=m) p (a.atPoint 0 x y)) ∧
    Cub.trial.density j x y = 96 * a.density x y * square (m:=m) p (a.atPoint 0 x y)

theorem TileCode.trace {m : Model} {d j : ℕ} {a : Tiles m} {p : Fin d → Lp ℝ 2 m.μ}
    (h : TileCode a p j) : (∑ i, ‖p i‖^2) = Cub.I j := by
  have i (k : Fin d) : Integrable (fun z => ‖p k z‖^2) m.μ := by
    simpa only [real_inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜:=ℝ) (p k) (p k))
  have total : Integrable (square (m:=m) p) m.μ :=
    integrable_finset_sum _ (f:=fun k z => ‖p k z‖^2) (fun k _ => i k)
  have g : (∑ k, ‖p k‖^2) = ∫ z, square (m:=m) p z ∂m.μ := by
    unfold square
    rw [integral_finset_sum _ (f:=fun k z => ‖p k z‖^2) (fun k _ => i k)]
    apply Finset.sum_congr rfl
    intro k _
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
  rw [g, a.transfer _ total, Cub.I]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  apply integral_congr_ae
  filter_upwards [hx] with y hy
  have eq : (∑ k, square (m:=m) p (a.atPoint k x y)) =
      ∑ _k : Fin 96, square (m:=m) p (a.atPoint 0 x y) :=
    Finset.sum_congr rfl (fun k _ => hy.1 k)
  rw [hy.2,eq,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring


structure Column {m : Model} {lam : ℕ → ℝ} (A : Laplace m lam)
    (t : Family) (d : ℕ) where
  p : Fin d → Lp ℝ 2 m.μ
  f : Fin d → m.H
  R : Fin d → m.H
  operator : ∀ i, (f i,R i + eigen t.idx • f i) ∈ A.graph
  localData : ∀ i, ∀ᵐ z ∂m.μ, ∃ l : Local,
    p i z = l.e₀.raw t l.p ∧ m.j (f i) z = l.e₀.raw t l.p + l.diff t ∧
    m.j (R i) z = l.defect t

variable {m : Model} {lam : ℕ → ℝ} {A : Laplace m lam} {t : Family} {d : ℕ}

def Column.fields (s : Column A t d) : Fields m lam t d where
  p := s.p
  f := s.f
  R := s.R
  localData := s.localData
  weak := by
    intro i k
    have h := A.green _ _ _ _ (A.eigen k) (s.operator i)
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_left] at h
    linarith only [h]

structure Tiling (lam : ℕ → ℝ) where
  model : Model
  atlas : Tiles model
  operator : Laplace model lam
  T : Column operator .T 3
  U : Column operator .U 4
  E : Column operator .E 2
  aT : TAction T.p
  aU : UAction U.p
  aE : EAction E.p
  codeT : TileCode atlas T.p 0
  codeU : TileCode atlas U.p 2
  codeE : TileCode atlas E.p 3

def Tiling.input (s : Tiling lam) : Input lam where
  model := s.model
  T := s.T.fields
  U := s.U.fields
  E := s.E.fields
  aT := s.aT
  aU := s.aU
  aE := s.aE
  normT := s.codeT.trace
  normU := s.codeU.trace
  normE := s.codeE.trace

theorem Tiling.bands (s : Tiling lam) : Bands lam := s.input.bands

theorem Tiling.enclosure {gap : ℝ} (s : Tiling lam) (budget : Budget lam)
    (first : lam 0 = gap) (minimal : ∀ i, gap ≤ lam i) :
    3.838886 ≤ gap ∧ gap ≤ 3.838889 := s.bands.enclosure budget first minimal

#print axioms TileCode.trace
#print axioms Column.fields
#print axioms Tiling.enclosure
end
end Bolza.Quasi.Lens
