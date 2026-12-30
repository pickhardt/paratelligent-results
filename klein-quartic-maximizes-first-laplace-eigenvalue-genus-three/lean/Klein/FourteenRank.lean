import FourteenRankTransfer

/-! In any integral symplectic basis of a genus-three surface, the
first three coordinates are paired with the last three. This supplies
all order-eight Pfaffian conditions, including repeated labels. -/
namespace Klein.Pf.Homology
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

abbrev Coordinates := Fin 6 → ℤ

def intersection (x y : Coordinates) : ℤ :=
  x 0 * y 3 - x 3 * y 0 + (x 1 * y 4 - x 4 * y 1) + (x 2 * y 5 - x 5 * y 2)

theorem skew (x y : Coordinates) : intersection x y = -intersection y x := by
  unfold intersection
  ring

def axis (i : Fin 6) : Coordinates := fun j => if i = j then 1 else 0

def basis : List Coordinates := [axis 0,axis 1,axis 2,axis 3,axis 4,axis 5]

theorem spans : Pairing.Spans intersection basis := by
  intro x
  refine ⟨[(x 0,axis 0),(x 1,axis 1),(x 2,axis 2),(x 3,axis 3),(x 4,axis 4),(x 5,axis 5)],?_,?_⟩
  · intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [basis]
  · intro y
    simp [Pairing.combine,intersection,axis]
    ring

theorem allEight (v : ℕ → Coordinates) {g : List ℕ} {M : Matrix}
    (read : ∀ i ∈ g, ∀ j ∈ g, M i j = intersection (v i) (v j)) :
    AllEight g M :=
  Pairing.allEight skew spans (by decide) v read

theorem coordinateMatrix (g : List ℕ) (v : ℕ → Coordinates) :
    AllEight g (fun i j => intersection (v i) (v j)) :=
  allEight v (fun _ _ _ _ => rfl)

#print axioms allEight
#print axioms coordinateMatrix
end Klein.Pf.Homology
