import XCode
import JTrace

/-! # Reading a selected pair of derivatives
The storage space for the sixteen real bulk coordinates carries
the two banks of each of the sixteen complex trace coordinates. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Finset
open scoped InnerProductSpace
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 38000

variable (b : HilbertBasis ℕ ℝ Bulk) (c : Calculus (ColumnSpace Bulk))
 (keep rest : ColumnSpace Bulk →ₗ[ℝ] Bundle)
 (split : ∀ x, ‖c.q x‖^2 = ‖keep x‖^2 + ‖rest x‖^2)

def coord (n : Bool) (i : ℕ) : ColumnSpace Bulk →ₗ[ℝ] K where
  toFun x := unpack b x n ⟨i % 8,Nat.mod_lt _ (by decide)⟩
  map_add' x y := by simp only [map_add,PiLp.add_apply]
  map_smul' r x := by simp only [map_smul,PiLp.smul_apply,RingHom.id_apply]

theorem coord_eq (n : Bool) (i : ℕ) (hi : i < 8) (x : ColumnSpace Bulk) :
    coord b n i x = unpack b x n ⟨i,hi⟩ := by
  unfold coord
  exact congrArg (unpack b x n) (Fin.ext (Nat.mod_eq_of_lt hi))

private theorem coord_norm (x : ColumnSpace Bulk) (n : Bool) :
    (∑ i ∈ range 8, ‖coord b n i x‖^2) = ∑ i : Fin 8, ‖unpack b x n i‖^2 := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by rw [coord_eq b n _ i.isLt]

def traces : TraceBanks c where
  K := K
  restriction := (unpack b).symm.toLinearEquiv.toLinearMap.comp keep
  complement := (unpack b).symm.toLinearEquiv.toLinearMap.comp rest
  split x := by
    change ‖c.q x‖ ^ 2 = ‖(unpack b).symm (keep x)‖^2 + ‖(unpack b).symm (rest x)‖^2
    rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,split]
  coord := coord b
  decode x := by
    rw [coord_norm,coord_norm,←decode,LinearIsometryEquiv.norm_map]

theorem restriction_norm (x : ColumnSpace Bulk) :
    ‖(traces b c keep rest split).restriction x‖ = ‖keep x‖ :=
  (unpack b).symm.norm_map _

theorem trace_coord (x : ColumnSpace Bulk) (n : Bool) (i : ℕ) (hi : i < 8) :
    (traces b c keep rest split).coord n i
      ((traces b c keep rest split).restriction x) = keep x n ⟨i,hi⟩ := by
  change coord b n i ((unpack b).symm (keep x)) = _
  rw [coord_eq b n i hi, LinearIsometryEquiv.apply_symm_apply]

theorem matrix (x : ColumnSpace Bulk) (i : ℕ) (hi : i < 8) (j : ℕ) (hj : j < 8) :
    (traces b c keep rest split).mirror.matrix x i j =
      ⟪keep x true ⟨j,hj⟩,keep x false ⟨i,hi⟩⟫_ℂ +
      ⟪keep x false ⟨j,hj⟩,keep x true ⟨i,hi⟩⟫_ℂ := by
  let t := traces b c keep rest split
  change ⟪coord b true j (t.restriction x),coord b false i (t.restriction x)⟫_ℂ +
    ⟪coord b false j (t.restriction x),coord b true i (t.restriction x)⟫_ℂ = _
  have e (n : Bool) (k : ℕ) (h : k < 8) :
      coord b n k (t.restriction x) = keep x n ⟨k,h⟩ := trace_coord b c keep rest split x n k h
  rw [e _ _ hj,e _ _ hi,e _ _ hj,e _ _ hi]

#print axioms traces
#print axioms matrix
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
