import LinkOps
import ColumnIntegral

/-! Exact interpretation of the stress integrator. Its first matrix is
formed from tangential times conjugated normal traces. Adding the conjugate
transpose exchanges the two traces and gives precisely the two summands
of the analytic stress. The even quadrature weights are real. -/

namespace Klein.Column
open Finset
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000

private theorem read_mat (f : ℕ → ℕ → Ball) (i j : ℕ) (hi : i < 8) (hj : j < 8) :
    mat (matrixOf f) i j = f i j := by
  have a : 8*i+j < 64 := by omega
  simp only [mat,polyCoeff,matrixOf,Array.getElem?_ofFn,dif_pos a,Option.getD]
  rw [show (8*i+j)/8 = i by omega,show (8*i+j)%8 = j by omega]

private def weightP (e : Edge) :=
  scale (e.speed*half) (subP #[1] (mulP e.z (barP e.z)))

private def summandP (e : Edge) (v : Array Field) (i j : ℕ) :=
  mulP (mulP (weightP e) (v[i]?.getD default).t) (barP (v[j]?.getD default).u)

private theorem read_map (v : Array Field) (f : Field → P) (i : ℕ) (hi : i < v.size) :
    (v.map f)[i]?.getD #[] = f (v[i]?.getD default) := by
  rw [Array.getElem?_map,Array.getElem?_eq_getElem hi]
  rfl

private theorem read_integral (e : Edge) (v : Array Field) (sz : v.size = 8)
    (i j : ℕ) (hi : i < 8) (hj : j < 8) :
    mat (integralMatrix e v) i j =
      integral (summandP e v i j) + (integral (summandP e v j i)).bar := by
  have hi' : i < v.size := by omega
  have hj' : j < v.size := by omega
  simp only [integralMatrix,read_mat _ _ _ hi hj,read_mat _ _ _ hj hi,read_map v _ i hi',
    read_map v _ j hj',summandP,weightP]

private def stressWeight (s : ℕ) (y : ℂ) :=
  (Slice.speed s/2) * (1 - (Slice.mirror s false).z y * (Slice.mirror s false).w y)

private theorem weight_enc (s : ℕ) (z : Enc (edge s).z (Slice.mirror s false).z)
    (speed : exactValue calibrated (edge s).speed = Slice.speed s) :
    Enc (weightP (edge s)) (stressWeight s) := by
  have w := z.bar (Slice.mirror s false).hw (fun y => ((Slice.mirror_reflected s false).coord y).symm)
  apply ((enc_one.sub (z.mul w)).scale_by ((edge s).speed*half)).congr
  intro y
  rw [exact_mul,speed,read_half_fixed,stressWeight]
  ring

private theorem weight_symm (s : ℕ) (y : ℂ) : conj (stressWeight s (conj y)) = stressWeight s y := by
  have speed : conj (Slice.speed s) = Slice.speed s := by
    unfold Slice.speed
    split
    · exact Complex.conj_ofReal _
    split
    · exact Complex.conj_ofReal _
    rw [map_mul,Complex.conj_ofReal,Complex.conj_ofReal]
  have hw : conj ((Slice.mirror s false).w (conj y)) = (Slice.mirror s false).z y :=
    (Slice.mirror_reflected s false).flip.coord y
  simp only [stressWeight,map_mul,map_div₀,map_sub,map_one,map_ofNat,speed,hw,
    (Slice.mirror_reflected s false).coord]
  ring

/-- One term in an entry, before adding the conjugate transpose. -/
private def product (s i j : ℕ) (normal : Bool) (y : ℂ) : ℂ :=
  stressWeight s y * (Trial.trace s i normal).field true y *
    (Trial.conjugateTrace (Trial.trace s j (!normal))).field true y

private theorem product_analytic (s i j : ℕ) (normal : Bool) :
    EdgeAnalytic (product s i j normal) (1*10^10*10^10) :=
  (((Slice.mirror s false).factor_bound (Slice.speed_bound s)).times
    ((Trial.trace s i normal).analytic true)).times
    ((Trial.conjugateTrace (Trial.trace s j (!normal))).analytic true)

private theorem product_symm (s i j : ℕ) (y : ℂ) :
    product s i j true y = conj (product s j i false (conj y)) := by
  simp only [product,Trial.mirror_conjugate,map_mul,weight_symm,starRingEnd_self_apply,
    Bool.not_true,Bool.not_false]
  ring

private theorem eval_quadrature {a : P} {F : ℂ → ℂ} (h : Enc a F) :
    exactValue calibrated (integral a) = quadrature F := by
  rw [integral_eq,quadrature]
  apply sum_congr rfl
  intro k hk
  exact congrArg (· * edgeWeight k) (h.coeff k (mem_range.mp hk))

private theorem product_pair (s i j : ℕ) :
    quadrature (product s i j false) + conj (quadrature (product s j i false)) =
      quadrature (Trial.stress s i j 0 true).value := by
  have eq : (Trial.stress s i j 0 true).value =
      fun y => product s i j false y + product s i j true y := by
    funext y
    change ((Trial.signedPhase true 0 * Slice.speed s)/2) *
      (1 - (Slice.mirror s false).z y * (Slice.mirror s false).w y) *
      ((Trial.trace s i false).field true y *
          (Trial.conjugateTrace (Trial.trace s j true)).field true y +
        (Trial.trace s i true).field true y *
          (Trial.conjugateTrace (Trial.trace s j false)).field true y) = _
    simp only [product,stressWeight,Trial.signedPhase,if_true,pow_zero,one_mul,
      Bool.not_false,Bool.not_true]
    ring
  have real_weight (n : ℕ) : conj (edgeWeight n) = edgeWeight n := by
    unfold edgeWeight
    split <;> simp
  rw [eq,quadrature,quadrature,quadrature,map_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  rw [disk_add (product_analytic s i j false) (product_analytic s i j true),
    disk_bar (product_analytic s j i false) (product_analytic s i j true) (product_symm s i j),
    add_mul,map_mul,real_weight]

theorem stress_phase (s i j n : ℕ) (positive : Bool) :
    quadrature (Trial.stress s i j n positive).value =
      Trial.signedPhase positive n * quadrature (Trial.stress s i j 0 true).value := by
  have e : (Trial.stress s i j n positive).value =
      fun y => Trial.signedPhase positive n * (Trial.stress s i j 0 true).value y := by
    funext y
    have u : Trial.signedPhase true 0 = 1 := by simp [Trial.signedPhase]
    simp only [StressFields.value,Trial.stress,u]
    ring
  rw [e,quadrature,quadrature,mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [disk_scale (Trial.stress s i j 0 true).analytic,mul_assoc]

theorem edge_integral_of_traces (s i j : ℕ) (hi : i < 8) (hj : j < 8)
    (z : Enc (edge s).z (Slice.mirror s false).z)
    (speed : exactValue calibrated (edge s).speed = Slice.speed s)
    (tr : ∀ k < 8, ∀ n : Bool, Enc (pick ((edgeFields (edge s))[k]?.getD default) n true)
      ((Trial.trace s k n).field true)) :
    exactValue calibrated (mat (integralMatrix (edge s) (edgeFields (edge s))) i j) =
      quadrature (Trial.stress s i j 0 true).value := by
  have sz : (edgeFields (edge s)).size = 8 := by simp only [edgeFields,Array.size_ofFn]
  have enc (a b : ℕ) (ha : a < 8) (hb : b < 8) :
      Enc (summandP (edge s) (edgeFields (edge s)) a b) (product s a b false) :=
    ((weight_enc s z speed).mul (tr a ha false)).mul
      ((tr b hb true).bar ((Trial.conjugateTrace (Trial.trace s b true)).analytic true)
        (Trial.mirror_conjugate s b true true))
  rw [read_integral _ _ sz _ _ hi hj,exact_add,exact_bar,
    eval_quadrature (enc i j hi hj),eval_quadrature (enc j i hj hi)]
  exact product_pair s i j

#print axioms stress_phase
#print axioms edge_integral_of_traces
end
end Klein.Column
