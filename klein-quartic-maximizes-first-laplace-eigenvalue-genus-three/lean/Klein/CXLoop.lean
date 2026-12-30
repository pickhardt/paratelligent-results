import CMGlue
import CXRim

/-! # Marked cuff paths on the quotient
Each half is nonexpanding in its arclength parameter. The two halves
meet at both seam endpoints, giving a closed path. This claim about
paths allows shortcuts through other tiles in the chain metric.
-/
namespace Klein.Hexagonal
open Real Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2900000
set_option maxRecDepth 20000

theorem edge_left (i j : Fin 6) :
    (onEdge i j 0).val = Pi.single i 1 := by
  simp [onEdge]

theorem edge_right (i j : Fin 6) :
    (onEdge i j 1).val = Pi.single j 1 := by
  simp [onEdge]

theorem left_seam (j : Fin 3) (a : ℝ) : rim j a 0 = seamPoint (j+2) 1 := by
  apply Subtype.ext
  rw [rim,sinh_zero,zero_div,edge_left,seamPoint,edge_right]
  fin_cases j <;> rfl

theorem right_seam (j : Fin 3) {a : ℝ} (ha : 0 < a) : rim j a a = seamPoint j 0 := by
  apply Subtype.ext
  rw [rim,sub_self,sinh_zero,zero_add,div_self (sinh_pos_iff.mpr ha).ne',
    edge_right,seamPoint,edge_left]

variable (p : Marking) (v : Fin 4) (j : Fin 3)

def halfCuff (b : Bool) (s : ℝ) := place p v b (rim j (width p (edgeAt v j)) s)

theorem half_cost (b : Bool) {s t : ℝ}
    (hs : s ∈ Icc 0 (width p (edgeAt v j))) (ht : t ∈ Icc 0 (width p (edgeAt v j))) :
    dist (halfCuff p v j b s) (halfCuff p v j b t) ≤ |s-t| := by
  rw [←rim_cost p v j hs ht]
  exact (net p).realized (.inside ..)

theorem half_cont (b : Bool) :
    ContinuousOn (halfCuff p v j b) (Icc 0 (width p (edgeAt v j))) := by
  apply LipschitzOnWith.continuousOn (K:=1)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using half_cost p v j b hx hy

theorem meet_zero : halfCuff p v j true 0 = halfCuff p v j false 0 := by
  rw [halfCuff,halfCuff,left_seam]
  exact seams p v true _ _

theorem meet_end :
    halfCuff p v j true (width p (edgeAt v j)) = halfCuff p v j false (width p (edgeAt v j)) := by
  rw [halfCuff,halfCuff,right_seam j (width_pos p _)]
  exact seams p v true _ _

def halfPath (b : Bool) : Path (halfCuff p v j b 0)
    (halfCuff p v j b (width p (edgeAt v j))) where
  toFun r := halfCuff p v j b (width p (edgeAt v j) * r.val)
  continuous_toFun := by
    apply (half_cont p v j b).comp_continuous (continuous_const.mul continuous_subtype_val)
    intro r
    exact ⟨mul_nonneg (width_pos p _).le r.property.1,
      mul_le_of_le_one_right (width_pos p _).le r.property.2⟩
  source' := by simp
  target' := by simp

def cuffLoop : Path (halfCuff p v j true 0) (halfCuff p v j true 0) :=
  (halfPath p v j true).trans ((halfPath p v j false).symm.cast
    (meet_end p v j) (meet_zero p v j))

#print axioms half_cost
#print axioms cuffLoop
end
end Klein.Hexagonal
