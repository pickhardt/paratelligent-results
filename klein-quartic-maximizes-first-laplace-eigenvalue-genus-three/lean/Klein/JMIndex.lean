import HJGroup
import HJClass
import HBResponse
namespace Klein.Stability
open Real Finset
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 30000

namespace ComplexColumn
open Symmetry
open Klein.Column (group class8 CMat)
open Klein.Column.Trial (backward inverseIndex)

def item (k : Symmetry.G) : Klein.Column.G :=
  group.get ⟨k.val,by have h := Projective.length; simp only [Projective.names,List.length_map] at h; omega⟩

theorem items : (List.finRange 336).map item = group := by
  have h := Projective.length
  simp only [Projective.names,List.length_map] at h
  apply List.ext_getElem (by simp [h])
  intro i hi hj
  simp [item]

theorem labelled (k : Symmetry.G) : Projective.label (item k) = Projective.cls k := by
  simp [item,Projective.cls,Projective.names]

/-- The 42 monomial transports sum to the projective class sum. -/
theorem select (f : Klein.Column.G → ℂ) :
    (∑ k ∈ range 42, f (class8[k]?.getD default)) =
    ∑ k : Symmetry.G, if Projective.cls k = 7 then f (item k) else 0 := by
  have a : ∀ l : List Klein.Column.G,
      (l.filter (fun x => Projective.label x == 7) |>.map f).sum =
        (l.map (fun g => if Projective.label g = 7 then f g else 0)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons g l ih =>
      by_cases h : Projective.label g = 7 <;> simp [h,ih]
  have b : (∑ k ∈ range 42, f (class8[k]?.getD default)) = (class8.map f).sum := by
    have u : (List.range 42).Nodup := List.nodup_range
    have eq : (List.range 42).toFinset = range 42 := by ext; simp
    rw [← eq, List.sum_toFinset _ u]
    rfl
  rw [b,← Projective.chosen,a,← items,List.map_map]
  rw [← List.sum_toFinset _ (List.nodup_finRange 336), List.toFinset_finRange]
  simp [Function.comp_def,labelled]

set_option maxHeartbeats 140000000 in
private theorem permCheck : (group.all fun g =>
    (List.range 8).all fun i => decide (
      inverseIndex g i < 8 ∧ (g.perm (inverseIndex g i)).1 = i ∧
      (g.perm i).1 < 8 ∧ inverseIndex g (g.perm i).1 = i)) = true := by
  decide +kernel

theorem valid (g : Klein.Column.G) (hg : g ∈ group) (i : ℕ) (hi : i < 8) :
    inverseIndex g i < 8 ∧ (g.perm (inverseIndex g i)).1 = i ∧
      (g.perm i).1 < 8 ∧ inverseIndex g (g.perm i).1 = i :=
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp permCheck g hg) i
    (List.mem_range.mpr hi))

end ComplexColumn
end
end Klein.Stability
