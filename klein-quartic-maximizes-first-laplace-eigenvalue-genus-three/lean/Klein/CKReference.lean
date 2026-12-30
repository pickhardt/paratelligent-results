import HDModel
import FourteenDegreeCoordinates

/-! # The distinguished Fenchel–Nielsen point

The certified interval for the heptagon equation gives existence by
the intermediate value theorem in HDModel. Strict monotonicity on the
positive axis makes the length independent of every choice. The regular
quadrilateral equations force all six signed twists, so they determine
a unique *marked point* in the prescribed strip and orientation.
-/
namespace Klein.Hexagonal
open Real Box Box.Tetra
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000

theorem scale_exists : ∃ d : ℝ, 0 < d ∧ cosh d = 1/2 + cos (2*π/7) := by
  obtain ⟨L,z,⟨r⟩⟩ := Pants.regular_exists
  exact ⟨L/8,div_pos r.positive (by norm_num),r.polygon⟩

def scale : ℝ := Classical.choose scale_exists

theorem scale_pos : 0 < scale := (Classical.choose_spec scale_exists).1

theorem polygon : cosh scale = 1/2 + cos (2*π/7) :=
  (Classical.choose_spec scale_exists).2

theorem scale_unique {d : ℝ} (hd : 0 ≤ d) (h : cosh d = 1/2 + cos (2*π/7)) :
    d = scale := by
  have e := h.trans polygon.symm
  have k := le_antisymm (cosh_le_cosh.mp e.le) (cosh_le_cosh.mp e.ge)
  rwa [abs_of_nonneg hd,abs_of_pos scale_pos] at k

def reference : ↥CuffDomain :=
  ⟨(fun i => if i.val < 6 then 4 * scale else scale),by
    intro i h
    simp only [if_pos h]
    exact mul_pos (by norm_num) scale_pos⟩

theorem coords (i : Fin 12) : reference.val i =
    if i.val < 6 then 4 * scale else scale := rfl

theorem reference_data : Reference (8 * scale) reference.val := by
  refine ⟨mul_nonneg (by norm_num) scale_pos.le,?_,?_⟩
  · rw [show 8 * scale / 8 = scale by ring]
    exact polygon
  · intro i
    rw [coords]
    split <;> ring

theorem scale_bounds : 0.49199328 ≤ scale ∧ scale ≤ 0.49199329 := by
  have k := reference_data.bounds
  rwa [show 8 * scale / 8 = scale by ring] at k

def regular : Pants.Regular (8 * scale) reference.val :=
  Pants.regular_of_reference reference_data

theorem unique {L : ℝ} {z : Point} (r : Pants.Regular L z) :
    L = 8 * scale ∧ z = reference.val := by
  have e := scale_unique (div_nonneg r.positive.le (by norm_num)) r.polygon
  have h : L = 8 * scale := by linarith only [e]
  refine ⟨h,?_⟩
  funext i
  rw [r.ref.coordinates,h,reference_data.coordinates]

theorem regular_iff {L : ℝ} {z : Point} :
    Nonempty (Pants.Regular L z) ↔ L = 8 * scale ∧ z = reference.val := by
  constructor
  · rintro ⟨r⟩
    exact unique r
  · rintro ⟨rfl,rfl⟩
    exact ⟨regular⟩

/-- Auxiliary values of a regular marking are only constrained on the
three four-sided polygons. Every chord that occurs there is fixed. -/
theorem chord {L : ℝ} {z : Point} (r : Pants.Regular L z) (i : ℕ)
    (hi : 12 ≤ i) (hu : i < 15) (j : Fin 4) :
    (r.arc i hi hu j).x = scale / 2 ∧ (r.arc i hi hu j).y = -(scale / 2) ∧
    r.extra i j.val = 0 := by
  have h := r.hit i hi hu j
  have c := (unique r).2
  have t : reference.val (twist (edge i j.val)) = scale := by
    rw [coords,if_neg]
    simp only [twist]
    omega
  rw [congrFun c (twist (edge i j.val)),t] at h
  have p := div_pos r.positive (by norm_num : (0:ℝ) < 8)
  have x := (r.arc i hi hu j).same (r.arc i hi hu 0) p
  rw [(r.arc i hi hu j).reflect p]
  exact ⟨by linarith only [h.1,x],by linarith only [h.1,x],h.2⟩

#print axioms regular
#print axioms regular_iff
#print axioms chord
end
end Klein.Hexagonal
