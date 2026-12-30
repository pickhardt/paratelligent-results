import HHBand
/-! # Transport of primitive homology under annular turns

The reference pairing is computed in integral symplectic coordinates.
Each individual route undergoes an ordered sequence of transvections.
Orthogonality of distinct cuffs allows replacing the current intersection
number at every step by its initial value.
-/
namespace Klein.Primitive
open Pf Pf.Homology Short Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

open Mark

def form : Coordinates →+ Coordinates →+ ℤ where
  toFun x :=
    { toFun := intersection x
      map_zero' := by simp [intersection]
      map_add' := by intro y z; simp [intersection];ring }
  map_zero' := by ext y; simp [intersection]
  map_add' := by intro x y; ext z; simp [intersection];ring

structure Reference (g : L) where
  y : ℕ → Coordinates
  count : ∀ i ∈ g, ∀ j ∈ g, (intersection (y i) (y j)).natAbs = if cross i j then 1 else 0

variable {g c q : L} {t : ℕ} {n : Matrix}
namespace Reference
variable (r : Reference g)
def B : Matrix := fun i j => intersection (r.y i) (r.y j)

theorem signed (bounds : ∀ i ∈ g, i < 64) : Signed g r.B := by
  refine ⟨bounds,fun i _ j _ => skew _ _,?_⟩
  intro i hi j hj
  have h := r.count i hi j hj
  unfold B
  split <;> split at h <;> first | contradiction | omega

theorem rank : Vanishes g r.B := fun t len _ sub => coordinateMatrix g r.y t len sub

/-- Apply the twists in reverse list order using the class after the
previous twists to evaluate the next transvection. -/
def act (n : Matrix) (t : ℕ) : L → Coordinates
  | [] => r.y t
  | i::s =>
    let x := act n t s
    x - (n t i * form x (r.y i)) • r.y i

variable (h : layout g c q = true)
include h in
theorem orthogonal {i j : ℕ} (u : i ∈ c) (v : j ∈ c) : form (r.y i) (r.y j) = 0 := by
  obtain ⟨_,_,cg,_,d,_⟩ := layoutFacts h
  have ij : cross i j = false := by simpa using List.all_eq_true.mp (List.all_eq_true.mp d i u) j v
  have k := r.count i (cg u) j (cg v)
  rw [ij] at k
  change intersection (r.y i) (r.y j) = 0
  simp at k
  exact k

include h in
theorem fixed {s : L} (sub : s ⊆ c) {i : ℕ} (u : i ∈ c) :
    form (r.act n t s) (r.y i) = r.B t i := by
  induction s with
  | nil => rfl
  | cons j s ih =>
    obtain ⟨v,w⟩ := List.cons_subset.mp sub
    simp only [act,map_sub,map_zsmul,AddMonoidHom.sub_apply,app_z,ih w,r.orthogonal h v u,
      smul_zero,sub_zero]

include h in
theorem action {s : L} (sub : s ⊆ c) :
    r.act n t s = wound r.B n r.y t s := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    obtain ⟨u,v⟩ := List.cons_subset.mp sub
    simp only [act,wound]
    rw [r.fixed h v u,ih v]
end Reference

variable {l : ℕ → ℝ} {a : Surface l} {rank : ℕ → ℕ} {r : Reference g} {z : ℤ}

/-- A topological identification of the four cut pieces, before any
simultaneous twist has been chosen. Only individual curve classes
and the lifts of the annular portions of quadrilaterals are needed. -/
structure Sewing (a : Surface l) (g c q : L) (rank : ℕ → ℕ) (r : Reference g)
    (z : ℤ) (n : Matrix) where
  bands : Bands a c q rank n
  identify : Coordinates →+ Coordinates
  orientation : ∀ x y, form (identify x) (identify y) = z * intersection x y
  direction : ℕ → ℤ
  unit : ∀ i ∈ g, Mark.Sign (direction i)
  route : ∀ i ∈ g, identify (a.v (rank i)) = direction i • r.act n i c

def raw (a : Surface l) (rank : ℕ → ℕ) : Matrix :=
  fun i j => intersection (a.v (rank i)) (a.v (rank j))

theorem Sewing.realize (s : Sewing a g c q rank r z n) (m : Match a g c q rank)
    (v : ℕ → ℤ) (sign : ∀ i, Mark.Sign (v i)) :
    Mark.Homology g c q (reorient (raw a rank) v z) r.B (fun i => v i * s.direction i)
      n form r.y := by
  refine ⟨?_,s.bands.strip m,skew,fun _ _ _ _ => rfl,?_⟩
  · intro i hi
    rcases sign i with u|u <;> rcases s.unit i hi with w|w <;> rw [u,w] <;> norm_num [Mark.Sign]
  intro i hi j hj
  have p := s.orientation (a.v (rank i)) (a.v (rank j))
  rw [s.route i hi,s.route j hj,r.action m.layout (List.Subset.refl _),
    r.action m.layout (List.Subset.refl _)] at p
  simp only [map_zsmul,app_z] at p
  simp only [Int.cast_id,zsmul_eq_mul] at p
  simp only [reorient,raw,map_zsmul,app_z]
  simp only [Int.cast_id,zsmul_eq_mul]
  linear_combination -(v i*v j)*p

#print axioms Sewing.realize
end
end Klein.Primitive
