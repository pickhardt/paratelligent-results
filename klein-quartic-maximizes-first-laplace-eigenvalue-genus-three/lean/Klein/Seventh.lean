import Classification
import Buckets
namespace Klein.Seed
open Klein.Pf
def base : List Nat := [1,2,3,4,5,6]
theorem upperLabels {s : List Nat} {A : Matrix} (a : Signed (base ++ s) A)
    (n : (base ++ s).Nodup) (nz : 0 ∉ s) (h : NoSeven (base ++ s)) : bounded s := by
  have seven : 7 ∉ s := by
    intro e
    apply h [1,2,3,4,5,6,7] _ (by decide +kernel)
    intro i hi
    simp [base] at hi ⊢
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [e]
  simp [base,List.nodup_cons] at n
  intro x hx
  refine ⟨?_,a.labels _ (List.mem_append_right _ hx)⟩
  by_cases u : x ≥ 8
  · exact u
  have l : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by omega
  rcases l with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all
end Klein.Seed
