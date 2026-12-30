import NLift
import NDevelop

/-! # The symmetries in the half-plane
Each of the 336 symmetries is covered by a real matrix, composed for the
reflections with z ↦ -conj z. -/
namespace Klein.Core.Cylinder
open MeasureTheory Real Set
open Klein.Stability Klein.Stability.Tiles.Triangulation Klein.Stability.Tiles.Triangulation.Standard
open Klein.Stability.Symmetry.Projective
open scoped UpperHalfPlane MatrixGroups ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 35000

/-- Reflection in the imaginary axis. -/
def mirror (z : ℍ) : ℍ := ⟨-conj (z:ℂ),by simpa using z.im_pos⟩

theorem mirror_coe (z : ℍ) : (mirror z : ℂ) = -conj (z:ℂ) := rfl

theorem mirror_mirror (z : ℍ) : mirror (mirror z) = z := by
  apply UpperHalfPlane.ext; simp [mirror_coe]

theorem mirror_point (s r : ℝ) : mirror (point s r) = point s (-r) := by
  apply UpperHalfPlane.ext
  apply Complex.ext
  · change -(point s r).re = (point s (-r)).re
    rw [point_re,point_re,sinh_neg,cosh_neg]; ring
  · change -(-(point s r).im) = (point s (-r)).im
    rw [point_im,point_im,cosh_neg,neg_neg]

/-- Conjugation of a matrix by the reflection. -/
def tilt : SL(2,ℝ) →* SL(2,ℝ) where
  toFun g := ⟨!![g.val 0 0,-g.val 0 1;-g.val 1 0,g.val 1 1],by
    have h := g.property
    rw [Matrix.det_fin_two] at h
    rw [Matrix.det_fin_two_of]; linarith⟩
  map_one' := by apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem tilt_tilt (g : SL(2,ℝ)) : tilt (tilt g) = g := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [tilt]

theorem tilt_vertical (s : ℝ) : tilt (vertical s) = vertical s := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [tilt,vertical]

theorem tilt_neg (g : SL(2,ℝ)) : tilt (-g) = -tilt g := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [tilt]

theorem mirror_smul (g : SL(2,ℝ)) (z : ℍ) : mirror (g • z) = tilt g • mirror z := by
  apply UpperHalfPlane.ext
  rw [mirror_coe,act_frac,act_frac]
  simp only [realFrac,tilt,mirror_coe,MonoidHom.coe_mk,OneHom.coe_mk,Matrix.of_apply,Matrix.cons_val',
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.empty_val',Matrix.cons_val_fin_one,
    map_div₀,map_add,map_mul,Complex.conj_ofReal,Complex.ofReal_neg]
  rw [neg_mul_neg,←neg_div]
  congr 1
  ring

def flipBy (b : Bool) (z : ℍ) : ℍ := if b then z else mirror z
def tiltBy (b : Bool) (g : SL(2,ℝ)) : SL(2,ℝ) := if b then g else tilt g

theorem flipBy_smul (b : Bool) (g : SL(2,ℝ)) (z : ℍ) : flipBy b (g • z) = tiltBy b g • flipBy b z := by
  cases b
  · exact mirror_smul g z
  · rfl

/-- The half-turn about i. -/
def half : SL(2,ℝ) := ⟨!![0,-1;1,0],by rw [Matrix.det_fin_two_of]; norm_num⟩

theorem half_point (s : ℝ) : half • point s 0 = point (-s) 0 := by
  apply UpperHalfPlane.ext
  rw [act_frac,point_axis,point_axis,exp_neg]
  simp [realFrac,half]
  have := Complex.exp_ne_zero (s:ℂ)
  field_simp
  ring_nf
  simp

/-- The matrix of a signed frame. -/
def plane (p : DeckFrame) : SL(2,ℝ) :=
  ⟨realMatrix p.q,(realMatrix_det _).trans p.unit⟩*(if p.pos then 1 else half)

def lifted {z : ℂ} (h : ‖z‖ < 1) : ℍ := ⟨upperPoint z,upper_pos h⟩

theorem lifted_turn {z : ℂ} (h : ‖z‖ < 1) :
    lifted (z := -conj z) (by simpa using h) = half • mirror (lifted h) := by
  apply UpperHalfPlane.ext
  rw [act_frac,mirror_coe]
  change upperPoint (-conj z) = realFrac half.val (-conj (upperPoint z))
  have a : 1-conj z ≠ 0 := upper_den_ne (by simpa using h)
  have b : 1+conj z ≠ 0 := by
    have := upper_den_ne (z := -conj z) (by simpa using h)
    rwa [sub_neg_eq_add] at this
  simp [realFrac,half,upperPoint]
  field_simp
  linear_combination (-1+conj z^2)*Complex.I_sq

theorem plane_act (p : DeckFrame) {z : ℂ} (h : ‖z‖ < 1) :
    lifted (p.maps h) = plane p • flipBy p.pos (lifted h) := by
  let g : SL(2,ℝ) := ⟨realMatrix p.q,(realMatrix_det _).trans p.unit⟩
  have k (y : ℂ) (hy : ‖y‖ < 1) : lifted (p.q.maps p.unit hy) = g • lifted hy := by
    apply UpperHalfPlane.ext
    rw [act_frac]
    exact upper_matrix_act p.q p.unit hy
  have e : lifted (p.maps h) = lifted (p.q.maps p.unit (z := DeckFrame.turn p.pos z) (by rwa [DeckFrame.norm_turn])) := rfl
  rw [e,k (DeckFrame.turn p.pos z) (by rwa [DeckFrame.norm_turn]),show plane p = g*(if p.pos then 1 else half) from rfl,mul_smul]
  congr 1
  by_cases c : p.pos
  · simp only [c,if_true,one_smul,flipBy]
  · simp only [c,flipBy]
    rw [if_neg (by simp),if_neg (by simp),←lifted_turn]

variable (u : UpperUniformization)

/-- The signed frame of a symmetry, seen in the orientation of the surface. -/
def seen (p : DeckFrame) : DeckFrame := DeckFrame.w1.mul (p.mul DeckFrame.w1)

theorem seen_pos (p : DeckFrame) : (seen p).pos = p.pos := by
  simp only [seen,DeckFrame.mul,DeckFrame.w1]; cases p.pos <;> rfl

theorem seen_at (p : DeckFrame) {z : ℂ} (h : ‖z‖ < 1) : (seen p).atZ z = conj (p.atZ (conj z)) := by
  rw [seen,DeckFrame.compose _ _ h,DeckFrame.compose _ _ h,DeckFrame.wall1,DeckFrame.wall1]

/-- The action of a symmetry on the surface, in the half-plane. -/
theorem motion_half {k : Symmetry.G} {p : DeckFrame} (hp : p.Named k) (w : ℍ) :
    motion u.data.edge k (u.p w) = u.p (plane (seen p) • flipBy p.pos w : ℍ) := by
  obtain ⟨z,hz,e⟩ := KSV.onto w.im_pos
  have hw : w = lifted hz := UpperHalfPlane.ext e.symm
  have r (y : ℂ) (hy : ‖y‖ < 1) : u.data.edge.disk.mapDisk y = u.p (upperPoint y) := u.data.disk.reads y hy
  have cz : ‖conj z‖ < 1 := by simpa using hz
  have g := (seen p).maps hz
  have a : u.data.edge.disk.mapDisk (diskAct DeckFrame.lifts k z) = u.data.edge.disk.mapDisk ((seen p).atZ z) := by
    refine (fibers u.data.edge (act_inside _ _ hz) g).mpr ?_
    rw [DeckFrame.lifts_at k hz,seen_at p hz]
    exact DeckFrame.orbit_conj ((DeckFrame.frame k).maps cz) (DeckFrame.equivalent _ _ (DeckFrame.frame_named k) hp cz)
  have b := motion_disk u.data.edge k hz
  rw [a,r _ hz,r _ g] at b
  rw [hw]
  refine Eq.trans b ?_
  rw [←seen_pos p,←plane_act]
  rfl

#print axioms motion_half
end
end Klein.Core.Cylinder
