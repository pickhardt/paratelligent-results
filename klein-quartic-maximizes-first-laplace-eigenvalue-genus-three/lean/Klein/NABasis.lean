import JBBasis
import JMBase
/-! Embed finite Euclidean spaces by coefficient vectors. The indices
are bookkeeping devices independent of spectral multiplicities. -/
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

def delta (i n : ℕ) : ℝ := if n=i then 1 else 0

theorem realization (i : ℕ) : ∃ y : H, ∀ k, b.coeff y k = delta i k := by
  obtain ⟨v,_,h⟩ := b.domain (delta i)
    (summable_of_ne_finset_zero (s:={i}) (fun n hn => by simp [delta,show n ≠ i by simpa using hn]))
    (summable_of_ne_finset_zero (s:={i}) (fun n hn => by simp [delta,show n ≠ i by simpa using hn]))
  exact ⟨c.u v,h⟩
def atom (i : ℕ) : H := (b.realization i).choose
theorem atom_at (i k : ℕ) : b.coeff (b.atom i) k = delta i k := (b.realization i).choose_spec k

theorem atom_inner (i : ℕ) (x : H) : ⟪b.atom i,x⟫ = b.coeff x i := by
  have eq := (b.parseval (b.atom i) x).unique (hasSum_single i (fun n hn => by
    simp only [b.atom_at,delta,if_neg hn,zero_mul]))
  simpa [b.atom_at,delta] using eq

def block {n : ℕ} (d : ℕ) : (Fin n → ℝ) →ₗ[ℝ] H where
  toFun x := ∑ i, x i • b.atom (d+i)
  map_add' := by intros;simp [add_smul,sum_add_distrib]
  map_smul' := by intros;simp [smul_sum,smul_smul]

theorem dual {n : ℕ} (d : ℕ) (x : Fin n → ℝ) (y : H) :
    ⟪b.block d x,y⟫ = ∑ i, x i * b.coeff y (d+i) := by
  change ⟪∑ i, x i • b.atom (d+i),y⟫ = _
  simp only [sum_inner,real_inner_smul_left,b.atom_inner]
theorem component {n : ℕ} (d : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    b.coeff (b.block d x) (d+i) = x i := by
  rw [← b.atom_inner,real_inner_comm,b.dual]
  simp [atom_at,delta,Fin.val_inj]
theorem block_norm {n : ℕ} (d : ℕ) (x : Fin n → ℝ) :
    ‖b.block d x‖^2 = ∑ i, x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,b.dual]
  exact sum_congr rfl fun i _ => by rw [b.component,sq]
#print axioms block_norm
end Tiles.Expansion
end
end Klein.Stability
