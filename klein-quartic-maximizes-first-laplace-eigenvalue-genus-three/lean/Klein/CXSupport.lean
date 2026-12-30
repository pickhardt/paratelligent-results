import CXMetric

/-! # Strict support of every side
A supporting plane through the Lorentz origin cuts the affine disk
in a straight line. Each of the six lines contains exactly its two
incident corners. All other corners lie strictly to the inside.
-/
namespace Klein.Hexagonal
open Real UnitVector
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 28000

def above (a : ℝ) (p : UnitVector) := sinh a * p.time - cosh a * p.y
def west (d : ℝ) (p : UnitVector) := sinh d * p.time - cosh d * p.x
def entry (d : ℝ) (p : UnitVector) := cosh d * p.time - sinh d * p.x
def topLeft (a e : ℝ) (p : UnitVector) :=
  sinh e * (cosh a * p.time - sinh a * p.y) - cosh e * p.x

theorem above_north (a : ℝ) (p : UnitVector) : above a (north a p) = -p.y := by
  simp only [above,north,east,swap]
  linear_combination -p.y * cosh_sq_sub_sinh_sq a

theorem west_east (a : ℝ) (p : UnitVector) : west a (east a p) = -p.x := by
  simp only [west,east]
  linear_combination -p.x * cosh_sq_sub_sinh_sq a

theorem entry_east (a : ℝ) (p : UnitVector) : entry a (east a p) = p.time := by
  simp only [entry,east]
  linear_combination p.time * cosh_sq_sub_sinh_sq a

theorem topLeft_north (a e : ℝ) (p : UnitVector) : topLeft a e (north a p) = west e p := by
  simp only [topLeft,west,north,east,swap]
  linear_combination sinh e * p.time * cosh_sq_sub_sinh_sq a

theorem entry_mirror (a d : ℝ) (p : UnitVector) :
    sinh a * entry d (east d p) - cosh a * (east d p).y = above a p := by
  rw [entry_east]
  rfl

variable {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
include ha hb
theorem across_pos (c : ℝ) :
    0 < sinh a * (cosh (crossing a b c) * cosh b) - cosh a * sinh b := by
  apply pos_of_mul_pos_left _ (sinh_pos_iff.mpr hb).le
  have z := add_pos (cosh_pos a) (mul_pos (cosh_pos b) (cosh_pos c))
  linear_combination -cosh b * seam_equation ha hb c -
    cosh a * cosh_sq_sub_sinh_sq b + z

include hc
theorem back_top :
    (sinh (crossing a c b) * (cosh a * cosh (crossing a b c)) -
      cosh (crossing a c b) * sinh (crossing a b c)) * sinh c =
    sinh (crossing a b c) * sinh a * cosh b := by
  have u : cosh a * cosh (crossing a b c) * sinh b - cosh (crossing a c b) * sinh c =
      sinh a * cosh b := by
    apply mul_left_cancel₀ (sinh_pos_iff.mpr ha).ne'
    linear_combination cosh a * seam_equation ha hb c - seam_equation ha hc b +
      cosh b * cosh_sq_sub_sinh_sq a
  linear_combination sinh (crossing a b c) * u -
    cosh a * cosh (crossing a b c) * crossing_sine ha hb hc

theorem back_last :
    (sinh (crossing a c b) * (cosh a * (cosh (crossing a b c) * cosh b) - sinh a * sinh b) -
      cosh (crossing a c b) * (sinh (crossing a b c) * cosh b)) * sinh c =
    sinh (crossing a b c) * sinh a := by
  linear_combination cosh b * back_top ha hb hc + sinh a * sinh b * crossing_sine ha hb hc +
    sinh (crossing a b c) * sinh a * cosh_sq_sub_sinh_sq b

def support (a b c : ℝ) : Fin 6 → UnitVector → ℝ :=
  ![UnitVector.x, UnitVector.y, west (crossing a b c),
    (fun p => sinh b * entry (crossing a b c) p - cosh b * p.y),
    topLeft a (crossing a c b),above a]

theorem support_0 (j : Fin 6) :
    if j = 0 ∨ j = 0+1 then support a b c 0 (tile a b c j) = 0
    else 0 < support a b c 0 (tile a b c j) := by
  have sd := sinh_pos_iff.mpr (crossing_pos ha hb c)
  have se := sinh_pos_iff.mpr (crossing_pos ha hc b)
  let d := crossing a b c
  let e := crossing a c b
  let f := crossing b c a
  fin_cases j
  · change UnitVector.x (north a base) = 0
    simp [above,west,entry,topLeft,north,swap,east,base]
  · rfl
  · change 0 < UnitVector.x (east d base)
    simp [above,west,entry,topLeft,north,swap,east,base]
    exact sinh_pos_iff.mp sd
  · change 0 < UnitVector.x (east d (north b base))
    simp [above,west,entry,topLeft,north,swap,east,base]
    exact mul_pos sd (cosh_pos _)
  · change 0 < UnitVector.x (east d (north b (east (-f) base)))
    rw [endpoint ha hb hc]
    simp [above,west,entry,topLeft,north,swap,east,base]
    exact mul_pos se (cosh_pos _)
  · change 0 < UnitVector.x (north a (east e base))
    simp [above,west,entry,topLeft,north,swap,east,base]
    exact sinh_pos_iff.mp se

omit hc in
theorem support_1 (j : Fin 6) :
    if j = 1 ∨ j = 1+1 then support a b c 1 (tile a b c j) = 0
    else 0 < support a b c 1 (tile a b c j) := by
  have sa := sinh_pos_iff.mpr ha
  have sb := sinh_pos_iff.mpr hb
  let d := crossing a b c
  let e := crossing a c b
  let f := crossing b c a
  fin_cases j
  · change 0 < UnitVector.y (north a base)
    simp [above,west,entry,topLeft,north,swap,east,base]
    exact sinh_pos_iff.mp sa
  · rfl
  · change UnitVector.y (east d base) = 0
    simp [above,west,entry,topLeft,north,swap,east,base]
  · change 0 < UnitVector.y (east d (north b base))
    simp [above,west,entry,topLeft,north,swap,east,base]
    exact sinh_pos_iff.mp sb
  · change 0 < UnitVector.y (east d (north b (east (-f) base)))
    simp [above,west,entry,topLeft,north,swap,east,base]
    exact mul_pos sb (cosh_pos _)
  · change 0 < UnitVector.y (north a (east e base))
    simp [above,west,entry,topLeft,north,swap,east,base]
    exact mul_pos sa (cosh_pos _)

theorem support_2 (j : Fin 6) :
    if j = 2 ∨ j = 2+1 then support a b c 2 (tile a b c j) = 0
    else 0 < support a b c 2 (tile a b c j) := by
  have sd := sinh_pos_iff.mpr (crossing_pos ha hb c)
  have sf := sinh_pos_iff.mpr (crossing_pos hb hc a)
  let d := crossing a b c
  let e := crossing a c b
  let f := crossing b c a
  fin_cases j
  · change 0 < west d (north a base)
    simp [above,west,entry,topLeft,north,swap,east,base]
    exact mul_pos sd (cosh_pos _)
  · change 0 < west d base
    simp [above,west,entry,topLeft,north,swap,east,base]
    exact sinh_pos_iff.mp sd
  · change west d (east d base) = 0
    rw [west_east]
    simp [above,west,entry,topLeft,north,swap,east,base]
  · change west d (east d (north b base)) = 0
    rw [west_east]
    simp [above,west,entry,topLeft,north,swap,east,base]
  · change 0 < west d (east d (north b (east (-f) base)))
    rw [west_east]
    simp [above,west,entry,topLeft,north,swap,east,base]
    exact sinh_pos_iff.mp sf
  · change 0 < west d (north a (east e base))
    rw [endpoint' ha hb hc]
    rw [west_east]
    simp [above,west,entry,topLeft,north,swap,east,base]
    exact mul_pos sf (cosh_pos _)

theorem support_3 (j : Fin 6) :
    if j = 3 ∨ j = 3+1 then support a b c 3 (tile a b c j) = 0
    else 0 < support a b c 3 (tile a b c j) := by
  have sb := sinh_pos_iff.mpr hb
  have sc := sinh_pos_iff.mpr hc
  let d := crossing a b c
  let e := crossing a c b
  let f := crossing b c a
  fin_cases j
  · change 0 < sinh b * entry d (north a base) - cosh b * (UnitVector.y (north a base))
    dsimp only [d]
    rw [crossing_swap]
    simpa only [entry,north,east,swap,base,mul_one,mul_zero,add_zero,sub_zero] using
      across_pos hb ha c
  · change 0 < sinh b * entry d base - cosh b * (UnitVector.y base)
    simp [above,west,entry,topLeft,north,swap,east,base]
    exact mul_pos sb (cosh_pos _)
  · change 0 < sinh b * entry d (east d base) - cosh b * (UnitVector.y (east d base))
    rw [entry_mirror]
    simp [above,west,entry,topLeft,north,swap,east,base]
    exact sinh_pos_iff.mp sb
  · change sinh b * entry d (east d (north b base)) - cosh b * (UnitVector.y (east d (north b base))) = 0
    rw [entry_mirror]
    rw [above_north]
    simp [above,west,entry,topLeft,north,swap,east,base]
  · change sinh b * entry d (east d (north b (east (-f) base))) - cosh b * (UnitVector.y (east d (north b (east (-f) base)))) = 0
    rw [entry_mirror]
    rw [above_north]
    simp [above,west,entry,topLeft,north,swap,east,base]
  · change 0 < sinh b * entry d (north a (east e base)) - cosh b * (UnitVector.y (north a (east e base)))
    rw [endpoint' ha hb hc]
    rw [entry_mirror]
    rw [above_north]
    simp [above,west,entry,topLeft,north,swap,east,base]
    exact sinh_pos_iff.mp sc

theorem support_4 (j : Fin 6) :
    if j = 4 ∨ j = 4+1 then support a b c 4 (tile a b c j) = 0
    else 0 < support a b c 4 (tile a b c j) := by
  have sa := sinh_pos_iff.mpr ha
  have sc := sinh_pos_iff.mpr hc
  have sd := sinh_pos_iff.mpr (crossing_pos ha hb c)
  have se := sinh_pos_iff.mpr (crossing_pos ha hc b)
  let d := crossing a b c
  let e := crossing a c b
  let f := crossing b c a
  fin_cases j
  · change 0 < topLeft a e (north a base)
    rw [topLeft_north]
    simp [above,west,entry,topLeft,north,swap,east,base]
    exact sinh_pos_iff.mp se
  · change 0 < topLeft a e base
    simp [above,west,entry,topLeft,north,swap,east,base]
    exact mul_pos se (cosh_pos _)
  · change 0 < topLeft a e (east d base)
    apply pos_of_mul_pos_left _ sc.le
    simp only [d,e,topLeft,north,east,swap,base,mul_one,mul_zero,add_zero,sub_zero,
      back_top ha hb hc]
    exact mul_pos (mul_pos sd sa) (cosh_pos _)
  · change 0 < topLeft a e (east d (north b base))
    apply pos_of_mul_pos_left _ sc.le
    simp only [d,e,topLeft,north,east,swap,base,mul_one,mul_zero,add_zero,sub_zero,
      back_last ha hb hc]
    exact mul_pos sd sa
  · change topLeft a e (east d (north b (east (-f) base))) = 0
    rw [endpoint ha hb hc]
    rw [topLeft_north]
    rw [west_east]
    simp [above,west,entry,topLeft,north,swap,east,base]
  · change topLeft a e (north a (east e base)) = 0
    rw [topLeft_north]
    rw [west_east]
    simp [above,west,entry,topLeft,north,swap,east,base]

theorem support_5 (j : Fin 6) :
    if j = 5 ∨ j = 5+1 then support a b c 5 (tile a b c j) = 0
    else 0 < support a b c 5 (tile a b c j) := by
  have sa := sinh_pos_iff.mpr ha
  have sc := sinh_pos_iff.mpr hc
  let d := crossing a b c
  let e := crossing a c b
  let f := crossing b c a
  fin_cases j
  · change above a (north a base) = 0
    rw [above_north]
    simp [above,west,entry,topLeft,north,swap,east,base]
  · change 0 < above a base
    simp [above,west,entry,topLeft,north,swap,east,base]
    exact sinh_pos_iff.mp sa
  · change 0 < above a (east d base)
    simp [above,west,entry,topLeft,north,swap,east,base]
    exact mul_pos sa (cosh_pos _)
  · change 0 < above a (east d (north b base))
    simpa only [above,north,east,swap,base,mul_one,mul_zero,add_zero,sub_zero] using
      across_pos ha hb c
  · change 0 < above a (east d (north b (east (-f) base)))
    rw [endpoint ha hb hc]
    rw [above_north]
    simp [above,west,entry,topLeft,north,swap,east,base]
    exact sinh_pos_iff.mp sc
  · change above a (north a (east e base)) = 0
    rw [above_north]
    simp [above,west,entry,topLeft,north,swap,east,base]


theorem support_all (i j : Fin 6) :
    if j = i ∨ j = i+1 then support a b c i (tile a b c j) = 0
    else 0 < support a b c i (tile a b c j) := by
  fin_cases i
  · exact support_0 ha hb hc j
  · exact support_1 ha hb j
  · exact support_2 ha hb hc j
  · exact support_3 ha hb hc j
  · exact support_4 ha hb hc j
  · exact support_5 ha hb hc j

/-- In the homogeneous model, all points of the hull lie on the
nonnegative side. Equality singles out the full closed edge. -/
theorem hull_support (i : Fin 6) (u : Hull) :
    let g := ∑ j, u.val j * support a b c i (tile a b c j)
    0 ≤ g ∧ (g = 0 ↔ ∀ j, j ≠ i → j ≠ i+1 → u.val j = 0) := by
  have pos (j : Fin 6) : 0 ≤ u.val j * support a b c i (tile a b c j) := by
    apply mul_nonneg (u.property.1 j)
    have h := support_all ha hb hc i j
    split at h
    · exact h.ge
    · exact h.le
  dsimp only
  refine ⟨Finset.sum_nonneg fun j _ => pos j,?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ => pos j]
  constructor
  · intro e j k r
    have h := support_all ha hb hc i j
    rw [if_neg (not_or.mpr ⟨k,r⟩)] at h
    exact (mul_eq_zero.mp (e j (Finset.mem_univ j))).resolve_right h.ne'
  · intro e j _
    have h := support_all ha hb hc i j
    split at h
    · rw [h,mul_zero]
    · rename_i r
      rw [e j (not_or.mp r).1 (not_or.mp r).2,zero_mul]

#print axioms support_all
#print axioms hull_support
end
end Klein.Hexagonal
