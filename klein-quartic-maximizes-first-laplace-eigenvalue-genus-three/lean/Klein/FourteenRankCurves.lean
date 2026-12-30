import FourteenRankMatrix
import FourteenRankArcs

/-! Interface from a finite indexed family of short geodesics to the
classification. It needs the cutting identities for complementary
components, the lift and cosine laws for two intersections, and the
ordinary interpretation of the signed count for at most one crossing.
No rank bound, signing, or bound on the number of cuffs is assumed. -/
namespace Klein.Pf.Homology
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

structure CurveGeometry (I : List ℕ) (v : ℕ → Coordinates) (length : ℕ → ℝ) (S : ℝ) where
  simple : ℕ → Prop
  meet : ℕ → ℕ → ℕ
  split : ∀ i ∈ I, ¬simple i → ∃ a b, S ≤ a ∧ S ≤ b ∧ a+b = length i
  twice : ∀ i ∈ I, ∀ j ∈ I, simple i → simple j → 2 ≤ meet i j →
    ArcData S (length i) (length j)
  count : ∀ i ∈ I, ∀ j ∈ I, simple i → simple j → meet i j ≤ 1 →
    (intersection (v i) (v j)).natAbs = meet i j
  components : (∀ i ∈ I, simple i) → DisjointCuts I meet

namespace CurveGeometry
variable {I : List ℕ} {v : ℕ → Coordinates} {length : ℕ → ℝ} {S : ℝ}
    (u : CurveGeometry I v length S) (sys : 3.92932 ≤ S) (short : ∀ i ∈ I, length i ≤ 4.55)

include sys short in
theorem embedded : ∀ i ∈ I, u.simple i := by
  intro i hi
  by_contra h
  obtain ⟨a,b,ha,hb,e⟩ := u.split i hi h
  linarith only [ha,hb,e,sys,short i hi]

include sys short in
theorem small : ∀ i ∈ I, ∀ j ∈ I, u.meet i j ≤ 1 := by
  intro i hi j hj
  by_contra h
  exact exclude_arcs sys (short i hi) (short j hj)
    (u.twice i hi j hj (u.embedded sys short i hi) (u.embedded sys short j hj) (by omega))

include sys short in
theorem absolute :
    ∀ i ∈ I, ∀ j ∈ I, (intersection (v i) (v j)).natAbs = u.meet i j :=
  fun i hi j hj => u.count i hi j hj (u.embedded sys short i hi)
    (u.embedded sys short j hj) (u.small sys short i hi j hj)

include u sys short in
theorem conditions :
    Signed (I.map (label v)) (matrix I v) ∧
    AllEight (I.map (label v)) (matrix I v) ∧
    (∀ t : List ℕ, (∀ i ∈ t, i ∈ I.map (label v)) → independent7 t ≠ true) :=
  ⟨sign_matrix (u.absolute sys short) (u.small sys short),rank I v,
   noSeven (u.absolute sys short) (u.small sys short) (u.components (u.embedded sys short))⟩

end CurveGeometry

/-- The exact list used by the short-curve classification. The final
conjunct unfolds the definition of NoSeven. -/
theorem first_nineteen {v : ℕ → Coordinates} {l : ℕ → ℝ} {S : ℝ}
    (u : CurveGeometry (List.range 19) v l S) (sys : 3.92932 ≤ S)
    (sorted : Monotone l) (last : l 18 < 4.19) :
    let g := (List.range 19).map (label v)
    let A := matrix (List.range 19) v
    Signed g A ∧ AllEight g A ∧
      (∀ t : List ℕ, (∀ i ∈ t, i ∈ g) → independent7 t ≠ true) := by
  apply u.conditions sys
  intro i hi
  have h := List.mem_range.mp hi
  exact (sorted (show i ≤ 18 by omega)).trans (by linarith only [last])

#print axioms CurveGeometry.embedded
#print axioms CurveGeometry.small
#print axioms CurveGeometry.conditions
#print axioms first_nineteen
end Klein.Pf.Homology
