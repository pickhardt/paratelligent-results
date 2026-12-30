import DSides
import DHull
import DPlane
import CXSupport

/-! # Separation from nonincident sides

Each support function is linear before Lorentz normalization. Its zero
set on the normalized hull therefore detects exactly the simplex edge.
This gives a uniform positive escape cost even when a point has several
different barycentric representatives. -/
namespace Klein.Hexagonal
open Real Finset UnitVector
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

theorem develop_support (a b c : ℝ) (i : Fin 6) (x : Hull) :
    support a b c i (develop (tile a b c) x) =
      (∑ j, x.val j * support a b c i (tile a b c j)) / √(gram (tile a b c) x x) := by
  let v := tile a b c
  let M (f : UnitVector → ℝ) :=
    f (develop v x) = moment v x.val f / √(gram v x x)
  have mt : M time := rfl
  have mx : M UnitVector.x := rfl
  have my : M UnitVector.y := rfl
  have lin {f g : UnitVector → ℝ} (hf : M f) (hg : M g) (s t : ℝ) :
      M (fun p => s * f p - t * g p) := by
    unfold M at *
    dsimp only
    rw [hf,hg,← mul_div_assoc,← mul_div_assoc,← sub_div]
    congr 1
    unfold moment
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  fin_cases i
  · exact mx
  · exact my
  · exact lin mt mx _ _
  · exact lin (lin mt mx (cosh (crossing a b c)) (sinh (crossing a b c))) my (sinh b) (cosh b)
  · exact lin (f := fun p => cosh a * p.time - sinh a * p.y) (g := UnitVector.x)
      (lin mt my (cosh a) (sinh a)) mx (sinh (crossing a c b)) (cosh (crossing a c b))
  · exact lin mt my _ _

variable {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
include ha hb hc

theorem support_develop_nonneg (i : Fin 6) (x : Hull) :
    0 ≤ support a b c i (develop (tile a b c) x) := by
  rw [develop_support]
  exact div_nonneg (hull_support ha hb hc i x).1 (sqrt_nonneg _)

theorem support_develop_zero (i : Fin 6) (x : Hull) :
    support a b c i (develop (tile a b c) x) = 0 ↔ LiesOn i x := by
  rw [develop_support,div_eq_zero_iff,or_iff_left (gram_root_pos _ _).ne']
  exact (hull_support ha hb hc i x).2

theorem liesOn_transfer (i : Fin 6) {x y : Hull}
    (h : chordCost (tile a b c) x y = 0) : LiesOn i x ↔ LiesOn i y := by
  rw [chord_develop,←plane_dist,dist_eq_zero] at h
  rw [←support_develop_zero ha hb hc,←support_develop_zero ha hb hc,h]

theorem clearance_nonincident (x : Hull) :
    ∃ R : ℝ, 0 < R ∧ ∀ i, ¬ LiesOn i x → ∀ y : Hull, LiesOn i y →
      R ≤ chordCost (tile a b c) x y :=
  clearance_if _ x (fun i => ¬ LiesOn i x)
    (fun i hi _ hy h => hi ((liesOn_transfer ha hb hc i h).mpr hy))

theorem clearance_off (x : Hull) (hx : ¬ OnSide x) :
    ∃ R : ℝ, 0 < R ∧ ∀ y : Hull, OnSide y → R ≤ chordCost (tile a b c) x y := by
  obtain ⟨R,hR,sep⟩ := clearance_nonincident ha hb hc x
  refine ⟨R,hR,?_⟩
  rintro y ⟨i,hi⟩
  exact sep i (fun h => hx ⟨i,h⟩) y hi

theorem clearance (x : Hull) (hx : ∀ i, 0 < x.val i) :
    ∃ R : ℝ, 0 < R ∧ ∀ y : Hull, OnSide y → R ≤ chordCost (tile a b c) x y :=
  clearance_off ha hb hc x (offSide_of_pos hx)

#print axioms clearance_nonincident
#print axioms clearance
end
end Klein.Hexagonal
