import WAreaWide
import WAreaFold
import TwentyDistinct
import TwentyReturn

/-! # Bringing an overlapping pair to the circular mirror

The neighboring center is within Euclidean radius 0.79 in the reference
chart. Folding and applying the circular reflection moves the center
inside the embedded disk. Its two antipodal lifts then coincide. -/
namespace Bolza.Quasi.Mirrors.Broad
open MeasureTheory Metric Tube PeriodDisk
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

private theorem gap (z v : ℂ) :
    ‖1-star z*v‖^2 - ‖v-z‖^2 = (1-‖z‖^2)*(1-‖v‖^2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  ring

theorem mirror_distance {v r : ℂ} (hr : ‖r‖ = 1)
    (k : Fin 16) (z : ℂ) (hv : diskSpin k v = (Triangle.a : ℂ)) :
    ‖circle (diskSpin k z)‖^2 = ‖shift z r v‖^2 := by
  have e : ‖(Triangle.a:ℂ) - star (diskSpin k z)‖ = ‖v-z‖ := by
    rw [← norm_star,star_sub,star_star,
      show star (Triangle.a:ℂ) = Triangle.a from Complex.conj_ofReal _,← hv,preserve_sub]
  have t := gap (diskSpin k z) (diskSpin k v)
  rw [preserve_sub,norm_diskSpin,norm_diskSpin,hv,mul_comm (star _),← gap] at t
  rw [circle,norm_div,div_pow,e,sub_left_inj.mp t,shift,norm_mul,hr,one_mul,norm_div,div_pow]

variable {X : Type} [MeasurableSpace X] {ν : Measure X}
    [TopologicalSpace X] {p : X → ℂ → X} {o : X} {f : Frame (Surface.area ν)}
    (h : Lifts (p o) (f.g 0) (f.g 1) (f.g 2))
    (c : Centered p) (sys : BolzaSystole p)
include h c sys

theorem neighbor_frame {z : ℂ} (hz : ‖z‖ ≤ 0.79)
    (hy : p o z ∈ f.closed o) (nz : z ≠ 0) :
    ∃ k : Fin 16, diskSpin k z = (Triangle.a:ℂ) := by
  have lo : 0.41 ≤ ‖z‖^2 :=
    le_of_not_ge fun q => nz (Frame.small_center h c sys q hy)
  have m : ‖z‖ < 1 := hz.trans_lt (by norm_num)
  obtain ⟨k,x,y,ang⟩ := fold z nz
  have n := norm_diskSpin k z
  have d : ‖diskSpin k z‖ < 1 := n.trans_lt m
  have a := h.relations (onto_center c o)
  have w : p o (diskSpin k z) ∈ f.closed o := by
    rw [← tail_diskSpin h k m]
    obtain ⟨j,hj⟩ := hy
    rw [← hj,← Frame.act_append]
    exact ⟨_,(Frame.reduce a _ _).symm⟩
  have v : p o (circle (diskSpin k z)) ∈ f.closed o := by
    rw [← h.cross _ d]
    exact Frame.stable a w 2
  have t := Frame.small_center h c sys
    (near_circle (by rwa [n]) (n.trans_le hz) x y ang) v
  exact ⟨k,by rw [← circle_involution d,t,circle_zero]⟩

/-- A word fixing the center acts on the full chart by one of the
sixteen angular symmetries. -/
theorem stabilizer {u : Word} (fix : f.act u o = o) :
    ∃ l : Fin 16, ∀ w : ℂ, ‖w‖ < 1 → f.act u (p o w) = p o (diskSpin l w) := by
  have a := h.relations (onto_center c o)
  let j := (Flag.split (Flag.normal u)).1
  let l := (Flag.split (Flag.normal u)).2
  have normal (w : ℂ) (hw : ‖w‖ < 1) :
      f.act u (p o w) = f.act (Flag.head j) (p o (diskSpin l w)) := by
    rw [Frame.reduce a u,Flag.word,Flag.form,Frame.act_append,tail_diskSpin h _ hw]
  have z := normal 0 (by norm_num)
  have e : diskSpin l 0 = 0 := norm_eq_zero.mp ((norm_diskSpin l 0).trans norm_zero)
  rw [e,c.center,fix] at z
  have j0 : j = 0 := Frame.distinct h c sys (show f.act (Flag.head j) o =
    f.act (Flag.head 0) o from z.symm)
  refine ⟨l,?_⟩
  intro w hw
  rw [normal w hw,j0]
  rfl

omit sys in
theorem left_word (u : Word) : ∃ s : Word, ∀ x, f.act s (f.act u x) = x := by
  have a := h.relations (onto_center c o)
  have one (i : Letter) : ∃ t : Word, ∀ x, f.act t (f.g i x) = x := by
    fin_cases i
    · exact ⟨[0],a.ff⟩
    · exact ⟨[1,1,1,1,1,1,1],a.rr⟩
    · exact ⟨[2],a.cc⟩
  induction u with
  | nil => exact ⟨[],fun _ => rfl⟩
  | cons i w ih =>
    obtain ⟨t,e⟩ := one i
    obtain ⟨s,q⟩ := ih
    exact ⟨s ++ t,fun x => by rw [Frame.act_append,Frame.act,e,q]⟩

#print axioms mirror_distance
#print axioms neighbor_frame
#print axioms stabilizer
#print axioms left_word
end
end Bolza.Quasi.Mirrors.Broad
