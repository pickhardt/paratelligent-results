import HDWord
import HDRegular

/-! # Consistency of the heptagon and chord normalizations

An explicit simultaneous solution of the chord, sign, strip and deck
integer conditions at the regular reference point. This verifies the
algebraic data alone. Realizing the data by geodesics remains geometric. -/
namespace Klein.Pants
open Real Box Box.Tetra
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

private def inclination (d : ℝ) :=
  seam d * sinh (d/2) * cosh (-(d/2)) - cosh (d/2) * sinh (-(d/2))

private def symmetric {d : ℝ} (pos : 0 < d) (poly : cosh d = 1/2 + cos (2*π/7)) :
    Chord d (inclination d) where
  x := d/2
  y := -(d/2)
  initial := rfl
  terminal := by
    unfold inclination
    rw [cosh_neg,sinh_neg]
    ring
  length := by
    rw [cosh_neg,sinh_neg]
    have c : cosh d = cosh (d/2)^2 + sinh (d/2)^2 :=
      (congrArg cosh (show d = 2*(d/2) by ring)).trans (cosh_two_mul _)
    have k := cosh_sq_sub_sinh_sq (d/2)
    have s := seam_identity pos poly
    rw [c] at s
    linarith only [s,k,congrArg (fun x => seam d * x) k]

def regular_of_reference {L : ℝ} {z : Point} (r : Reference L z) : Regular L z where
  positive := by linarith only [r.bounds.1]
  polygon := r.polygon
  cuffs := cuff_value r
  strip p := by
    rw [twist_value r,abs_le]
    constructor <;> linarith only [r.bounds.1]
  orientation := by rw [twist_value r]; linarith only [r.bounds.1]
  projection _ := inclination (L/8)
  arc _ _ _ _ := symmetric (by linarith only [r.bounds.1]) r.polygon
  extra _ _ := 0
  join _ _ _ _ := by
    rw [twist_value r,Int.cast_zero]
    simp only [symmetric]
    ring

open private Klein.Box.edgeBounds Klein.Box.heptagon from BoxReference
theorem regular_exists : ∃ L : ℝ, ∃ z : Point, Nonempty (Regular L z) := by
  have h : 1/2 + cos (2*π/7) ∈ Set.Icc (cosh 0.49199328) (cosh 0.49199329) := by
    constructor <;> linarith only [Klein.Box.edgeBounds,Klein.Box.heptagon]
  obtain ⟨d,hd,e⟩ := intermediate_value_Icc
    (by norm_num : (0.49199328:ℝ) ≤ 0.49199329) continuous_cosh.continuousOn h
  let z : Point := fun i => if i.val < 6 then (8*d)/2 else (8*d)/8
  have r : Reference (8*d) z :=
    ⟨by linarith only [hd.1],by rw [show 8*d/8=d by ring]; exact e,fun _ => rfl⟩
  exact ⟨8*d,z,⟨regular_of_reference r⟩⟩

#print axioms regular_exists
end
end Klein.Pants
