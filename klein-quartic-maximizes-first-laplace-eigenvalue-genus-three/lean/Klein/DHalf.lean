import DCone

/-! # The developed hexagon is the intersection of its half-planes

The six support functions extend to linear forms on the Lorentz
space. The cone lemma therefore gives weights for any point satisfying
the six inequalities, including points on the faces.
-/

namespace Klein.Hexagonal
open Finset UnitVector Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000

def ambient (p : UnitVector) : Ambient := ![p.time,p.x,p.y]

def wall (a b c : ℝ) : Fin 6 → Form :=
  let T : Form := LinearMap.proj 0
  let X : Form := LinearMap.proj 1
  let Y : Form := LinearMap.proj 2
  let d := crossing a b c
  let e := crossing a c b
  ![X, Y, sinh d • T - cosh d • X,
    sinh b • (cosh d • T - sinh d • X) - cosh b • Y,
    sinh e • (cosh a • T - sinh a • Y) - cosh e • X,
    sinh a • T - cosh a • Y]

theorem wall_ambient (a b c : ℝ) (i : Fin 6) (p : UnitVector) :
    wall a b c i (ambient p) = support a b c i p := by
  fin_cases i <;> rfl

theorem ambient_continuous : Continuous ambient := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_time
  · exact continuous_x
  · exact continuous_y

theorem support_continuous (a b c : ℝ) (i : Fin 6) :
    Continuous (support a b c i) := by
  have h := (wall a b c i).continuous_of_finiteDimensional.comp ambient_continuous
  simpa only [Function.comp_def,wall_ambient] using h

variable {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
include ha hb hc

theorem wall_cone :
    CutsCone (wall a b c) (fun i => ambient (tile a b c i)) := by
  intro i j
  simp only [wall_ambient]
  exact support_all ha hb hc i j

theorem realize_support (p : UnitVector) (hp : ∀ i, 0 ≤ support a b c i p) :
    ∃ u : Hull, develop (tile a b c) u = p ∧
      ((∀ i, 0 < support a b c i p) → ∀ i, 0 < u.val i) := by
  obtain ⟨w,hw,hpos,he⟩ := cone_weights (wall_cone ha hb hc) (ambient p)
    (by simpa only [wall_ambient] using hp)
  have ht : moment (tile a b c) w time = p.time := by
    have h := congrFun he 0
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul] at h
    exact h
  have hx : moment (tile a b c) w UnitVector.x = p.x := by
    have h := congrFun he 1
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul] at h
    exact h
  have hy : moment (tile a b c) w UnitVector.y = p.y := by
    have h := congrFun he 2
    simp only [sum_apply,Pi.smul_apply,smul_eq_mul] at h
    exact h
  have hs : 0 < ∑ i, w i := by
    refine lt_of_le_of_ne (sum_nonneg fun i _ => hw i) ?_
    intro e
    have hz := (sum_eq_zero_iff_of_nonneg fun i _ => hw i).mp e.symm
    exact p.positive.ne (by simpa [moment,fun i => hz i (mem_univ _)] using ht)
  obtain ⟨u,hu,h⟩ := realize_moments (tile a b c) w hw hs p 1 zero_lt_one
    (ht.trans (one_mul _).symm) (hx.trans (one_mul _).symm) (hy.trans (one_mul _).symm)
  refine ⟨u,h,fun k i => ?_⟩
  rw [hu]
  exact div_pos (hpos (by simpa only [wall_ambient] using k) i) hs

theorem tile_halfplanes (p : UnitVector) :
    p ∈ Set.range (develop (tile a b c)) ↔ ∀ i, 0 ≤ support a b c i p := by
  constructor
  · rintro ⟨u,rfl⟩ i
    exact support_develop_nonneg ha hb hc i u
  · intro hp
    obtain ⟨u,h,_⟩ := realize_support ha hb hc p hp
    exact ⟨u,h⟩

theorem off_strict (x : Hull) (hx : ¬ OnSide x) :
    ∀ i, 0 < support a b c i (develop (tile a b c) x) := by
  intro i
  exact lt_of_le_of_ne (support_develop_nonneg ha hb hc i x)
    (fun e => hx ⟨i,(support_develop_zero ha hb hc i x).mp e.symm⟩)

theorem tile_strict (p : UnitVector) :
    (∃ x : Hull, (∀ i, 0 < x.val i) ∧ develop (tile a b c) x = p) ↔
      ∀ i, 0 < support a b c i p := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact off_strict ha hb hc x (offSide_of_pos hx)
  · intro hp
    obtain ⟨u,h,k⟩ := realize_support ha hb hc p (fun i => (hp i).le)
    exact ⟨u,k hp,h⟩

theorem positive_of_off (x : Hull) (hx : ¬ OnSide x) :
    ∃ y : Hull, (∀ i, 0 < y.val i) ∧ develop (tile a b c) y = develop (tile a b c) x :=
  (tile_strict ha hb hc _).mpr (off_strict ha hb hc x hx)

#print axioms tile_halfplanes
#print axioms tile_strict
end
end Klein.Hexagonal
