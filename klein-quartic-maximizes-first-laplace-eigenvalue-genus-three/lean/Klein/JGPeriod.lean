import JGWalk
import JGLane
import JGDecode

/-! # Extracting primitive indices from closed lifts

A deck element is a signed power of a primitive one. Pairing with
one crossed cuff gives a unit. This determines the multiplicity even
for the two omitted circuits, for which no length data are given. -/
namespace Klein.Pants
open Box Box.Tetra Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 40000
namespace Weave
open Mark Pf Pf.Homology Primitive
variable {g c q : Mark.L}


theorem some_edge (i : ℕ) (hi : i < 15) : which i < 7 := by unfold which; split <;> omega

theorem start (i : ℕ) : 0 < count i := by unfold count;split <;> decide

theorem parity {i : ℕ} {r : Lift} (ok : Allowed i r) :
    Legal c (which i) (decode c i r) := by
  intro p _
  unfold which decode
  by_cases h : i < 12
  · simp only [if_pos h, if_pos (by omega : i/3<4)]
    split
    · rename_i k; simpa only [if_pos h] using ok _ k
    · exact ⟨0,by decide⟩
  · simp only [if_neg h, if_neg (by omega : ¬i-8<4)]
    split
    · rename_i k; simpa only [if_neg h] using ok _ k
    · exact ⟨0,by decide⟩

variable {l : ℕ → ℝ} {a : Surface l} {rank : ℕ → ℕ}
  {d : Double c} {x : Point} {z : ℤ}

structure Periods (d : Double c) (a : Surface l) (x : Point) (z : ℤ) where
  positive : Positive x
  transport : Coordinates →+ Coordinates
  orientation : ∀ u v, form (transport u) (transport v) = z * intersection u v
  root : ℕ → Lift → ℕ
  laps : ℕ → Lift → ℤ
  axial : ℕ → Lift → ℝ
  homology : ∀ j < 7, ∀ r, Legal c j r →
    d.loop j r = laps j r • transport (a.v (root j r))
  period : ∀ j < 7, ∀ r, Legal c j r →
    axial j r = ((laps j r).natAbs : ℝ) * l (root j r)
  support : ∀ i < 15, ∀ r s : Lift, Legal c (which i) r → Legal c (which i) s →
    (∀ j < count i, r (here c i j) = s (here c i j)) → root (which i) r = root (which i) s
  walk : ∀ i < 15, ∀ r, Legal c (which i) r → Nonempty
    (Walk x i (fun j => r (here c i j)) (axial (which i) r))

namespace Periods
variable (b : Periods d a x z) (n : Primitive.Named g c q)

include n in
theorem primitive {i : ℕ} (hi : i < 15) {r : Lift} (ok : Legal c (which i) r) :
    (b.laps (which i) r).natAbs = 1 := by
  have h := (verify n).2.2.2.2.2.2.2.1 ⟨i,hi⟩
  have e := d.read _ (some_edge i hi) _ ok (here c i 0) (visited (r:=r) n hi (start i)).1
  rw [b.homology _ (some_edge i hi) _ ok,map_zsmul,app_z] at e
  simp only [Int.cast_id,zsmul_eq_mul] at e
  have u := congrArg Int.natAbs e
  change (flow c (which i) (here c i 0)).natAbs = 1 at h
  rw [Int.natAbs_mul,h] at u
  exact Nat.dvd_one.mp ⟨_,u.symm⟩

def index (i : ℕ) (r : Lift) := b.root (which i) (decode c i r)

include n in
theorem identify {i : ℕ} (hi : i < 15) {r s : Lift} (ok : Legal c (which i) s)
    (eq : ∀ j < count i, r j = s (here c i j)) (p : Allowed i r) :
    readIndex b.index i r = b.root (which i) s := by
  have f : Allowed i (fun j => r (j % count i)) := by
    intro j hj
    dsimp only
    rw [Nat.mod_eq_of_lt hj]
    exact p j hj
  refine b.support i hi _ _ (parity f) ok ?_
  intro j hj
  rw [(visited (r:=fun j => r (j % count i)) n hi hj).2,Nat.mod_eq_of_lt hj,eq j hj]

include n in
theorem holonomy (i : ℕ) (hi : i < 15) (r : Lift) (ok : Allowed i r) :
    1/2 * Box.Spin.trace (product x i r) = cosh (l (readIndex b.index i r) / 2) := by
  let u := decode c i r
  have v : Legal c (which i) u := parity ok
  have w (j : ℕ) (hj : j < count i) : r j = u (here c i j) := (visited n hi hj).2.symm
  rw [b.identify n hi v w ok]
  obtain ⟨f⟩ := b.walk i hi u v
  have h := f.close b.positive
  rw [b.period _ (some_edge i hi) _ v,b.primitive n hi v,Nat.cast_one,one_mul,
    read_product] at h
  rw [read_product,← h]
  apply Pants.agree Iff.rfl
  intro j hj
  rw [block,block,halfTurn,halfTurn,w j hj]

#print axioms holonomy
end Periods
end Weave
end
end Klein.Pants
