import VIdentifyArea
import VQuotient
import WEvaluation

/-! # The 336 symmetries of the quartic
The left translations of the tiling descend to the quartic. They are
homeomorphisms, preserve area and are given in the disk by explicit motions. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open MeasureTheory Symmetry.Canonical ComplexColumn Symmetry.Projective Symmetry.Fano DeckFrame
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 35000
attribute [local instance] EdgeModel.finite
local instance : BorelSpace KleinCurve :=
  Subtype.borelSpace {A : M | ∃ p, Cone p ∧ A = projector p}
variable (u : EdgeModel)

/-- The translation of a chamber is the lifted motion, up to the deck group. -/
theorem place_move (k : Symmetry.G) (x : Faces) :
    u.disk.mapDisk (position (moveFace k x)) = u.disk.mapDisk (diskAct lifts k (position x)) := by
  have h := Hurwitz.shift.maps (x.2.property.1 : ‖x.2.val‖ < 1)
  apply (fibers u (pos_in _) (act_inside _ _ (pos_in x))).mpr
  have e : (item k).times (item x.1) = item ((relative k).symm x.1) := by
    obtain ⟨j,hj⟩ := labelled_element (times_mem _ _ (named k) (named x.1))
    have s := solve hj.symm
    rw [←hj]
    exact congrArg item ((Equiv.eq_symm_apply _).mpr s)
  exact lifts_product k x.1 _ e _ h

def motion (k : Symmetry.G) (p : KleinCurve) : KleinCurve :=
  surfacePoint u (moveFace k (Function.surjInv (onto u) p))

/-- In the disk a symmetry is an explicit motion. -/
theorem motion_disk (k : Symmetry.G) {z : ℂ} (hz : ‖z‖ < 1) :
    motion u k (u.disk.mapDisk z) = u.disk.mapDisk (diskAct lifts k z) := by
  let x := Function.surjInv (onto u) (u.disk.mapDisk z)
  have e : u.disk.mapDisk (position x) = u.disk.mapDisk z := Function.surjInv_eq (onto u) _
  refine (place_move u k x).trans ?_
  exact (fibers u (act_inside _ _ (pos_in x)) (act_inside _ _ hz)).mpr
    (lifts_normal k _ _ (pos_in x) hz ((fibers u (pos_in x) hz).mp e))

theorem motion_surface (k : Symmetry.G) (x : Faces) :
    motion u k (surfacePoint u x) = surfacePoint u (moveFace k x) :=
  (motion_disk u k (pos_in x)).trans (place_move u k x).symm

theorem motion_continuous (k : Symmetry.G) : Continuous (motion u k) := by
  have h := point_cont u
  have qm := h.isClosedMap.isQuotientMap h (onto u)
  rw [qm.continuous_iff,show motion u k ∘ surfacePoint u = surfacePoint u ∘ moveFace k from
    funext (motion_surface u k)]
  exact h.comp (Broken.move_cont k)

theorem motion_measure (k : Symmetry.G) : MeasurePreserving (motion u k) u.area u.area := by
  have s := surface_preserving u
  refine ⟨(motion_continuous u k).measurable,?_⟩
  have c := s.comp (Broken.move_preserving k)
  conv_lhs => rw [←s.map_eq]
  rw [Measure.map_map (motion_continuous u k).measurable s.measurable,
    show motion u k ∘ surfacePoint u = surfacePoint u ∘ moveFace k from funext (motion_surface u k)]
  exact c.map_eq

/-- The symmetries compose like the group. -/
theorem motion_mul (i j k : Symmetry.G) (e : (item i).times (item j) = item k) (p : KleinCurve) :
    motion u k p = motion u i (motion u j p) := by
  obtain ⟨x,rfl⟩ := onto u p
  have h := pos_in x
  change motion u k (u.disk.mapDisk (position x)) = motion u i (motion u j (u.disk.mapDisk (position x)))
  rw [motion_disk u k h,motion_disk u j h,motion_disk u i (act_inside _ _ h)]
  exact (fibers u (act_inside _ _ h) (act_inside _ _ (act_inside _ _ h))).mpr (lifts_product i j k e _ h)

theorem motion_one (p : KleinCurve) : motion u 0 p = p := by
  obtain ⟨x,rfl⟩ := onto u p
  rw [motion_surface,move_zero]

/-- The number η of the arithmetic model is 2 cos(2π/7). -/
theorem eta_cos : Hurwitz.eta = 2*Real.cos (2*Real.pi/7) := by
  obtain ⟨h,p⟩ := Hurwitz.eta_spec
  set x := 2*Real.cos (2*Real.pi/7) with hx
  have half : 1 < x := by
    have k : Real.cos (Real.pi/3) < Real.cos (2*Real.pi/7) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [Real.cos_pi_div_three] at k
    linarith
  have c : x^3+x^2-2*x-1 = 0 := by
    -- cos 4θ = cos 3θ for θ = 2π/7
    have e : Real.cos (4*(2*Real.pi/7)) = Real.cos (3*(2*Real.pi/7)) := by
      rw [show 4*(2*Real.pi/7) = 2*Real.pi-3*(2*Real.pi/7) by ring,Real.cos_two_pi_sub]
    rw [show 4*(2*Real.pi/7) = 2*(2*(2*Real.pi/7)) by ring,Real.cos_two_mul,Real.cos_two_mul,Real.cos_three_mul] at e
    have q : (x-2)*(x^3+x^2-2*x-1) = 0 := by rw [hx]; linear_combination 2*e
    rcases mul_eq_zero.mp q with r|r
    · have t : x < 2 := by
        have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (show 2*Real.pi/7 ≤ Real.pi by linarith [Real.pi_pos])
          (by positivity : 0 < 2*Real.pi/7)
        rw [Real.cos_zero] at this; linarith
      linarith
    · exact r
  have h' : Hurwitz.eta^3+Hurwitz.eta^2-2*Hurwitz.eta-1 = 0 := by
    have k := h; unfold cubic at k; linear_combination k
  have f : (Hurwitz.eta-x)*(Hurwitz.eta^2+Hurwitz.eta*x+x^2+Hurwitz.eta+x-2) = 0 := by
    linear_combination h'-c
  rcases mul_eq_zero.mp f with r|r
  · linarith
  · nlinarith

/-- The systole of the deck group: a nontrivial deck motion has half trace at
least cosh(4s), so it translates by at least 8s, where cosh s = 1/2+cos(2π/7). -/
theorem deck_systole {s : ℝ} (hs : Real.cosh s = 1/2+Real.cos (2*Real.pi/7)) {f : Motion}
    (hf : f ∈ Hurwitz.gamma) (ne : f.origin ≠ 0 ∨ f.phase ≠ 1) :
    Real.cosh (4*s)^2 ≤ f.halfTraceSq := by
  have m := Hurwitz.minimum.2 ⟨f,hf,ne,rfl⟩
  have e : Real.cosh s = (1+Hurwitz.eta)/2 := by rw [hs,eta_cos]; ring
  have h' : Hurwitz.eta^3+Hurwitz.eta^2-2*Hurwitz.eta-1 = 0 := by
    have k := Hurwitz.eta_spec.1; unfold cubic at k; linear_combination k
  have c : Real.cosh (4*s) = (2+3*Hurwitz.eta+Hurwitz.eta^2)/2 := by
    have two (t : ℝ) : Real.cosh (2*t) = 2*Real.cosh t^2-1 := by
      rw [Real.cosh_two_mul]; linarith [Real.cosh_sq_sub_sinh_sq t]
    rw [show 4*s = 2*(2*s) by ring,two,two,e]
    linear_combination (Hurwitz.eta/2+3/2)*h'
  rw [c]
  refine le_trans (le_of_eq ?_) m
  ring

#print axioms deck_systole
#print axioms motion_measure
#print axioms motion_mul
end
end Klein.Stability.Tiles.Triangulation.Standard
