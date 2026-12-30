import NABasis
namespace Klein.Stability
open MeasureTheory Real Finset
open scoped RealInnerProductSpace ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 34000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B]
  {μ : Measure S} {ν : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {g : ℝ}

namespace Tiles.Expansion
open Symmetry
variable {c : Calculus H} (b : Expansion c g)

def writePair : Parts →ₗ[ℝ] H :=
  (b.block 0).comp (LinearMap.fst _ _ _) + (b.block 6).comp (LinearMap.snd _ _ _)
def readPair : H →ₗ[ℝ] Parts where
  toFun x := (fun i => b.coeff x (0+i),fun i => b.coeff x (6+i))
  map_add' := by intros;simp; exact ⟨rfl,rfl⟩
  map_smul' := by intros;simp; exact ⟨rfl,rfl⟩

theorem separated {d k : ℕ} (h : ∀ i : V, d+i.val ≠ k) (x : Vec V) :
    b.coeff (b.block d x) k = 0 := by
  rw [← b.atom_inner,real_inner_comm,b.dual]
  exact sum_eq_zero fun i _ => by rw [b.atom_at,delta,if_neg (h i),mul_zero]

theorem retrieve (x : Parts) : b.readPair (b.writePair x) = x := by
  change ((fun i : V => b.coeff (b.block 0 x.1 + b.block 6 x.2) (0+i.val)),
    fun i : V => b.coeff (b.block 0 x.1 + b.block 6 x.2) (6+i.val)) = x
  apply Prod.ext
  · funext i
    dsimp only
    rw [map_add,Pi.add_apply,b.component,b.separated (fun j => by omega),add_zero]
  · funext i
    dsimp only
    rw [map_add,Pi.add_apply,b.component,b.separated (fun j => by omega),zero_add]

theorem pair_inner (x : Parts) (y : H) :
    ⟪b.writePair x,y⟫ = dot x.1 (b.readPair y).1 + dot x.2 (b.readPair y).2 := by
  change ⟪b.block 0 x.1 + b.block 6 x.2,y⟫ = _
  rw [inner_add_left,b.dual,b.dual]
  rfl

def axes : TangentFrame H where
  put := b.writePair
  get := b.readPair
  read := b.retrieve
  metric x y := by rw [b.pair_inner,b.retrieve]

theorem contract (y : H) :
    dot (b.readPair y).1 (b.readPair y).1 + dot (b.readPair y).2 (b.readPair y).2 ≤ ‖y‖^2 := by
  have h := sq_nonneg ‖b.writePair (b.readPair y)-y‖
  rw [norm_sub_sq_real,b.pair_inner,← real_inner_self_eq_norm_sq (b.writePair _),b.pair_inner,b.retrieve] at h
  linarith only [h]

#print axioms contract
end Tiles.Expansion
end
end Klein.Stability
