import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Tactic.Linarith

/-! # The shifted weak equation on a closed graph

Write a Sobolev test function and its gradient as a single point of a
closed real subspace of H × L. Repeating the first coordinate embeds
this space into the Hilbert sum H ⊕ H ⊕ L with its energy norm.
Projection of (a,0,b) gives the weak solution with source a + ∇*b.
This construction also proves covariance under graph symmetries.
-/
namespace Bolza.Green
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1900000
set_option maxRecDepth 13000

structure WeakGraph (H L : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L] where
  space : Submodule ℝ (H × L)
  closed : IsClosed (space : Set (H × L))

namespace WeakGraph
variable {H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    (D : WeakGraph H L)

private abbrev Triple (H L : Type) := WithLp 2 (H × WithLp 2 (H × L))

private def inject (a : H × L) : Triple H L :=
  (WithLp.equiv 2 _).symm (a.1,(WithLp.equiv 2 _).symm (0,a.2))

private def repeatFirst (a : H × L) : Triple H L :=
  (WithLp.equiv 2 _).symm (a.1,(WithLp.equiv 2 _).symm a)

private def tail : Triple H L →ₗ[ℝ] H × L where
  toFun x := (x.snd.fst,x.snd.snd)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def source : H × L →ₗ[ℝ] Triple H L where
  toFun := inject
  map_add' a b := by
    change (a.1+b.1,((0:H),a.2+b.2)) = (a.1+b.1,((0:H)+0,a.2+b.2))
    rw [add_zero]
  map_smul' r a := by
    change (r • a.1,((0:H),r • a.2)) = (r • a.1,(r • (0:H),r • a.2))
    rw [smul_zero]

private def diagonal : Submodule ℝ (Triple H L) where
  carrier := {x | x.fst = x.snd.fst ∧ tail x ∈ D.space}
  zero_mem' := ⟨rfl,D.space.zero_mem⟩
  add_mem' := by
    rintro x y ⟨hx,px⟩ ⟨hy,py⟩
    exact ⟨congrArg₂ (· + ·) hx hy, D.space.add_mem px py⟩
  smul_mem' := by
    rintro r x ⟨hx,px⟩
    exact ⟨congrArg (r • ·) hx, D.space.smul_mem r px⟩

private theorem diagonal_closed : IsClosed (D.diagonal : Set (Triple H L)) := by
  have c : Continuous (fun z : Triple H L => z.fst) := continuous_fst
  have d : Continuous (tail : Triple H L → H × L) := continuous_snd
  exact (isClosed_eq c (continuous_fst.comp d)).inter (D.closed.preimage d)

variable [CompleteSpace H] [CompleteSpace L]

private instance diagonal_complete : CompleteSpace D.diagonal :=
  D.diagonal_closed.completeSpace_coe

def solve : H × L →ₗ[ℝ] H × L :=
  tail.comp (D.diagonal.subtype.comp (D.diagonal.orthogonalProjection.toLinearMap.comp source))

theorem mem (a : H × L) : D.solve a ∈ D.space :=
  (D.diagonal.orthogonalProjection (source a)).property.2

theorem test (a : H × L) {v : H × L} (hv : v ∈ D.space) :
    ⟪(D.solve a).2,v.2⟫_ℝ + 2*⟪(D.solve a).1,v.1⟫_ℝ =
    ⟪a.1,v.1⟫_ℝ + ⟪a.2,v.2⟫_ℝ := by
  let y : D.diagonal := ⟨repeatFirst v,rfl,hv⟩
  let z := D.diagonal.orthogonalProjection (source a)
  have e := D.diagonal.inner_orthogonalProjection_eq_of_mem_right y (source a)
  change ⟪z.val.fst,v.1⟫_ℝ + (⟪z.val.snd.fst,v.1⟫_ℝ + ⟪z.val.snd.snd,v.2⟫_ℝ) =
    ⟪a.1,v.1⟫_ℝ + (⟪(0:H),v.1⟫_ℝ + ⟪a.2,v.2⟫_ℝ) at e
  rw [z.property.1,inner_zero_left,zero_add] at e
  change ⟪z.val.snd.snd,v.2⟫_ℝ + 2*⟪z.val.snd.fst,v.1⟫_ℝ = _
  linarith only [e]

theorem unique (a : H × L) {f : H × L} (hf : f ∈ D.space)
    (h : ∀ v ∈ D.space, ⟪f.2,v.2⟫_ℝ + 2*⟪f.1,v.1⟫_ℝ =
      ⟪a.1,v.1⟫_ℝ + ⟪a.2,v.2⟫_ℝ) : f = D.solve a := by
  let v := f - D.solve a
  have hv : v ∈ D.space := D.space.sub_mem hf (D.mem a)
  have eq : ‖v.2‖^2 + 2*‖v.1‖^2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    change ⟪f.2 - (D.solve a).2,v.2⟫_ℝ + 2*⟪f.1 - (D.solve a).1,v.1⟫_ℝ = _
    rw [inner_sub_left,inner_sub_left]
    linarith only [h v hv,D.test a hv]
  have e₁ : v.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (by linarith only [eq,sq_nonneg ‖v.1‖,sq_nonneg ‖v.2‖]))
  have e₂ : v.2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (by linarith only [eq,sq_nonneg ‖v.1‖,sq_nonneg ‖v.2‖]))
  exact sub_eq_zero.mp (Prod.ext e₁ e₂)

theorem commutes (U : H ≃ₗᵢ[ℝ] H) (V : L ≃ₗᵢ[ℝ] L)
    (inv : ∀ v : H × L, (U v.1,V v.2) ∈ D.space ↔ v ∈ D.space)
    (a : H × L) : D.solve (U a.1,V a.2) = (U (D.solve a).1,V (D.solve a).2) := by
  symm
  apply D.unique _ ((inv _).mpr (D.mem a))
  rintro ⟨x,y⟩ h
  obtain ⟨w,rfl⟩ := U.surjective x
  obtain ⟨z,rfl⟩ := V.surjective y
  have m : (w,z) ∈ D.space := (inv (w,z)).mp h
  simpa only [U.inner_map_map,V.inner_map_map] using D.test a m

#print axioms solve
#print axioms test
#print axioms unique
#print axioms commutes
end WeakGraph
end
end Bolza.Green
