import XSelect

/-! # The mirror as one oriented circuit

The triangle vertices O, P, Q have orders 7, 2, 3. The increasing wall
coordinates run O→Q, O→P and P→Q respectively. At a vertex of order m
the continuation lies m sectors away. Starting on the bright face,
cross the other wall first and alternate the two reflections. An even
number of crossings keeps the face bright. For odd m the outgoing ray
is the other wall after m−1 crossings, and for even m it is the same
wall after m crossings. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Atlas Gallery Finset
open scoped RealInnerProductSpace ComplexConjugate Topology ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option maxRecDepth 34000

def path (n : ℕ) : ℕ :=
  [0,28,31,8,20,15,3,29,30,10,22,13,1,26,33,11,23,12][n % 18]?.getD 0

def backwards (n : ℕ) : Bool := decide (n % 2 = 1)

theorem path_cycle : path 18 = path 0 ∧ backwards 18 = backwards 0 := by decide +kernel

theorem path_period (n : ℕ) : path (n + 18) = path n ∧ backwards (n + 18) = backwards n := by
  unfold path backwards
  rw [Nat.add_mod_right,show (n + 18) % 2 = n % 2 by omega]
  exact ⟨rfl,rfl⟩

theorem path_inj : Set.InjOn path ↑(Finset.range 18) := by
  have h : Function.Injective (fun n : Fin 18 => path n.val) := by
    apply List.nodup_ofFn.mp
    decide +kernel
  intro i hi j hj e
  exact congrArg Fin.val (h (a₁:=⟨i,mem_range.mp hi⟩) (a₂:=⟨j,mem_range.mp hj⟩) e)

theorem path_image : (Finset.range 18).image path = Gallery.bank := by decide +kernel

theorem path_cover (b : ℕ) : b ∈ Gallery.bank ↔ ∃ n < 18, path n = b := by
  rw [← path_image,Finset.mem_image]
  simp only [mem_range]

theorem path_bright (n : ℕ) (h : n < 18) : path n ∈ Gallery.bank :=
  (path_cover _).mpr ⟨n,h,rfl⟩

theorem path_lt (n : ℕ) (h : n < 18) : path n ∈ Finset.range 36 :=
  Gallery.partition (path_bright n h)

theorem path_all (n : ℕ) : path n < 36 := by
  have e : path (n % 18) = path n := by simp [path]
  exact mem_range.mp (e ▸ path_lt (n % 18) (Nat.mod_lt _ (by decide)))

/-- The upper endpoint is the one with parameter +1. -/
def vertexOrder (s : Wall) (upper : Bool) : ℕ :=
  if upper then (if s = 1 then 2 else 3) else (if s = 2 then 2 else 7)

def incident (s : Wall) (upper : Bool) : Wall :=
  if upper then (if s = 2 then 0 else 2) else (if s = 1 then 0 else 1)

def outgoing (s : Wall) (upper : Bool) : Wall :=
  if vertexOrder s upper % 2 = 0 then s else incident s upper

def spin (s t : Wall) (g : Column.G) : ℕ → Column.G
  | 0 => g
  | k+1 => ((spin s t g k).times (Column.side t)).times (Column.side s)

/-- The two consecutive reflections have exactly the indicated order. -/
theorem order_exact (s : Wall) (u : Bool) :
    let e : Column.G := ⟨1,0,0,1⟩
    let rotate := spin s (incident s u) e
    rotate (vertexOrder s u) = e ∧ ∀ k : Fin (vertexOrder s u), k.val ≠ 0 → rotate k.val ≠ e := by
  fin_cases s <;> cases u <;> decide +kernel

def pathWall (n : ℕ) := Glass.wallAt (path n)
def pathFace (n : ℕ) := faceOf ⟨path n,path_all n⟩
def exitOrder (n : ℕ) := vertexOrder (pathWall n) (!backwards n)
def exitWall (n : ℕ) := incident (pathWall n) (!backwards n)

set_option maxHeartbeats 42000000 in
private theorem turns : ∀ n : Fin 18,
    pathWall (n.val + 1) = outgoing (pathWall n) (!backwards n) ∧
    vertexOrder (pathWall (n.val + 1)) (backwards (n.val + 1)) = exitOrder n ∧
    (tile (path (n.val + 1))).2 =
      spin (pathWall n) (exitWall n) (tile (path n)).2 (exitOrder n / 2) := by
  decide +kernel

theorem path_step (n : ℕ) (h : n < 18) :
    pathWall (n + 1) = outgoing (pathWall n) (!backwards n) ∧
    vertexOrder (pathWall (n + 1)) (backwards (n + 1)) = exitOrder n ∧
    (tile (path (n + 1))).2 =
      spin (pathWall n) (exitWall n) (tile (path n)).2 (exitOrder n / 2) :=
  turns ⟨n,h⟩

def spinFace (s t : Wall) (a : Face) : ℕ → Face
  | 0 => a
  | k+1 => reflect false s (reflect false t (spinFace s t a k))

theorem spinFace_rep (s t : Wall) (a : Face) (k : ℕ) :
    Atlas.rep (spinFace s t a k) = spin s t (Atlas.rep a) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [spinFace,Atlas.crossing,Atlas.step,if_false,Bool.false_eq_true,ih,spin]

theorem pathFace_rep (n : ℕ) : Atlas.rep (pathFace n) = (tile (path n)).2 :=
  faceOf_rep _

theorem path_face_step (n : ℕ) (h : n < 18) :
    pathFace (n + 1) = spinFace (pathWall n) (exitWall n) (pathFace n) (exitOrder n / 2) := by
  apply Fin.ext
  rw [← Atlas.encode,← Atlas.encode (spinFace _ _ _ _),spinFace_rep,
    pathFace_rep,pathFace_rep,(path_step n h).2.2]

#print axioms path_inj
#print axioms path_cover
#print axioms order_exact
#print axioms path_step
#print axioms path_face_step


end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut

