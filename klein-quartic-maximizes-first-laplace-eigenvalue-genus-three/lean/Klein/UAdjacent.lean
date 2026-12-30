import UPlace

/-! Adjacent copies of the closed triangle meet along exactly the
prescribed edge. After transporting both copies back to a common frame,
the three reflections stay inside the patch protected by the trace bound. -/
namespace Klein.Stability.Tiles.Triangulation
open Symmetry.Canonical ComplexColumn Symmetry.Projective
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 29000

namespace Hurwitz

theorem central_injective {x y : ℂ} (hx : ‖x‖ ≤ 0.753) (hy : ‖y‖ ≤ 0.753)
    (e : Related gamma x y) : x = y := by
  have diam : ‖x-y‖^2 < (121:ℝ)/10 * ((1-‖x‖^2)*(1-‖y‖^2)) := by
    simpa [centered,Motion.atZ] using (centered 0).window_bound hx hy
  have ux := hx.trans_lt (by norm_num : (0.753:ℝ)<1)
  have uy := hy.trans_lt (by norm_num : (0.753:ℝ)<1)
  obtain ⟨f,hf,rfl⟩ := e
  by_contra ne
  have hn : f.origin ≠ 0 ∨ f.phase ≠ 1 := by
    by_contra! h
    exact ne (by simp [Motion.atZ,h.1,h.2])
  have tr := lower eta_spec.1 eta_spec.2 hf hn
  obtain ⟨_,_,be,_,_,_⟩ := bounds eta_spec.1 eta_spec.2
  have esq : (1.246:ℝ)^2 ≤ eta^2 := pow_le_pow_left₀ (by norm_num) be.1 _
  have lo : 7.29 ≤ 2+3*eta+eta^2 := by linarith only [be.1,esq]
  have le : (121:ℝ)/10 ≤ f.halfTraceSq - 1 := by
    linarith only [tr,pow_le_pow_left₀ (by norm_num) lo 2]
  have a : 0 ≤ 1-‖x‖^2 := by nlinarith only [ux,norm_nonneg x]
  have b : 0 ≤ 1-‖f.atZ x‖^2 := by nlinarith only [uy,norm_nonneg (f.atZ x)]
  exact not_le.mpr diam
    ((mul_le_mul_of_nonneg_right le (mul_nonneg a b)).trans (f.trace_displacement ux))

private theorem edge_norm {z : ℂ} (hz : ‖z‖ < 1) :
    ‖j0.lowerRow (-conj z)‖^2 * (1-‖side z‖^2) = 1-‖z‖^2 := by
  have h := j0.norm_relation j0_unit (-conj z)
  have u : ‖-conj z‖ < 1 := by simpa using hz
  have d : ‖j0.lowerRow (-conj z)‖ * ‖side z‖ = ‖j0.upper (-conj z)‖ := by
    rw [←norm_mul,side,act,mul_div_cancel₀ _ (j0.inside_den j0_unit u)]
  rw [←d,mul_pow,norm_neg,Complex.norm_conj] at h
  rwa [mul_sub,mul_one]


private theorem side_small {z : ℂ} (h : z ∈ region) : ‖side z‖ ≤ 0.753 := by
  obtain ⟨hz,hx,hy,h⟩ := h
  have a : ‖z‖ ≤ z.re + z.im := by
    have sq : ‖z‖^2 = z.re * z.re + z.im * z.im := by
      rw [Complex.sq_norm,Complex.normSq_apply]
    nlinarith only [sq,hx,hy,mul_nonneg hx hy]
  have b : z.re + z.im ≤ z.re + t eta*z.im :=
    add_le_add le_rfl (le_mul_of_one_le_left hy (by linarith only [trace_limits.1]))
  have c : 1+‖z‖^2 ≤ 2 := by nlinarith only [hz,norm_nonneg z]
  have e := mul_le_mul radial_limits.2 c (by positivity) (by norm_num)
  have s : ‖z‖ ≤ 0.6 := by linarith only [a,b,h,e]
  have D : ‖j0.lowerRow (-conj z)‖^2 ≤ 1.18 := by
    have upper : Real.sqrt (t eta^2-3)*(1+‖z‖^2)-2*(z.re+t eta*z.im) ≤ 1.2 := by
      linarith only [e,a,b,norm_nonneg z]
    have m := mul_le_mul_of_nonneg_left upper radial_limits.1.le
    linarith only [circle z,m,radial_limits.2]
  have u : ‖side z‖ < 1 := DeckFrame.w0.maps hz
  have pos : 0 ≤ 1-‖side z‖^2 := by nlinarith only [u,norm_nonneg (side z)]
  have v := mul_le_mul_of_nonneg_right D pos
  rw [edge_norm hz] at v
  nlinarith only [v,s,norm_nonneg z,norm_nonneg (side z)]

private theorem side_fixed_short {z : ℂ} (h : z ∈ region) (short : ‖side z‖ ≤ ‖z‖) :
    side z = z := by
  have D : ‖j0.lowerRow (-conj z)‖^2 ≤ 1 := by
    apply le_of_mul_le_mul_right _ (show 0 < 1-‖z‖^2 by nlinarith only [h.1,norm_nonneg z])
    rw [one_mul]
    conv_rhs => rw [←edge_norm h.1]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) short 2) _) (sq_nonneg _)
  apply (side_fixed h.1).mpr
  apply le_antisymm h.2.2.2
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ radial_limits.1
  linarith only [circle z,D]

end Hurwitz
open Hurwitz
namespace DeckFrame

theorem wall_small (w : Fin 3) {x : ℂ} (h : x ∈ region) : ‖(wall w).atZ x‖ ≤ 0.753 := by
  rcases (show w=0 ∨ w=1 ∨ w=2 by omega) with rfl|rfl|rfl
  · exact side_small h
  · change ‖w1.atZ x‖ ≤ _
    rw [wall1,Complex.norm_conj]
    exact region_small h
  · change ‖w2.atZ x‖ ≤ _
    rw [wall2,norm_neg,Complex.norm_conj]
    exact region_small h

theorem match_adjacent (i : Symmetry.G) (w : Fin 3) {z z' : ℂ} (hz : z ∈ sector)
    (ht : z' ∈ sector)
    (rel : Related gamma (place (Atlas.reflect false w i) z) (place i z')) :
    (wall w).atZ (swap z) = swap z' := by
  obtain ⟨k,h⟩ := labelled_element (Atlas.wall w)
  have t : (item i).times (item k) = item (Atlas.reflect false w i) := by
    rw [h,enumeration,enumeration,Atlas.crossing]
    rfl
  have p := named_mul _ _ (frame_named i) (wall_named w k h) t
  have n := swap_maps hz.1
  have m := swap_maps ht.1
  have a := (wall w).maps n
  have b := (frame i).maps a
  have e := equivalent _ _ p (frame_named _) n
  rw [compose _ _ n] at e
  have r := orbit_conj (place_in _ hz.1) rel
  rw [place_at _ hz.1,place_at _ ht.1,starRingEnd_self_apply,starRingEnd_self_apply] at r
  have eqn := (frame i).inv.normal b (orbit_trans b e r)
  rw [(frame i).reverse a,(frame i).reverse m] at eqn
  exact central_injective (wall_small w ((sector_iff hz.1).mp hz))
    (region_small ((sector_iff ht.1).mp ht)) eqn

theorem wall_eq {x y : ℂ} (h : x ∈ region) (k : y ∈ region) (w : Fin 3)
    (m : (wall w).atZ x = y) (n : (wall w).atZ y = x) : x = y := by
  rcases (show w=0 ∨ w=1 ∨ w=2 by omega) with rfl|rfl|rfl
  · change side x = y at m
    change side y = x at n
    rcases le_total ‖y‖ ‖x‖ with t|t
    · exact (side_fixed_short h (by rwa [m])).symm.trans m
    · exact n.symm.trans (side_fixed_short k (by rwa [n]))
  · change w1.atZ x = y at m
    rw [wall1] at m
    apply Complex.ext
    · exact (Complex.conj_re x).symm.trans (congrArg Complex.re m)
    · have l := congrArg Complex.im m
      rw [Complex.conj_im] at l
      linarith only [l,h.2.2.1,k.2.2.1]
  · change w2.atZ x = y at m
    rw [wall2] at m
    apply Complex.ext
    · have l := congrArg Complex.re m
      rw [Complex.neg_re,Complex.conj_re] at l
      linarith only [l,h.2.1,k.2.1]
    · simpa only [Complex.neg_im,Complex.conj_im,neg_neg] using congrArg Complex.im m

/-- Gluing across a wall identifies exactly the two copies of each point of that wall. -/
theorem adjacent_iff (i : Symmetry.G) (w : Fin 3) {z z' : ℂ}
    (hz : z ∈ sector) (ht : z' ∈ sector) :
    Related gamma (place (Atlas.reflect false w i) z) (place i z') ↔ z = z' ∧ onEdge w z := by
  constructor
  · intro rel
    have m := match_adjacent i w hz ht rel
    have rev := orbit_symm (place_in _ hz.1) rel
    have n := match_adjacent (Atlas.reflect false w i) w ht hz (by rwa [Atlas.reflect_twice])
    have e := wall_eq ((sector_iff hz.1).mp hz) ((sector_iff ht.1).mp ht) w m n
    refine ⟨?_,(wall_iff w hz.1).mp (m.trans e.symm)⟩
    simpa only [swap_involution hz.1,swap_involution ht.1] using congrArg swap e
  · rintro ⟨rfl,he⟩
    exact across i w hz.1 he

theorem across_iff (i : Symmetry.G) (w : Fin 3) {z : ℂ} (hz : z ∈ sector) :
    Related gamma (place (Atlas.reflect false w i) z) (place i z) ↔ onEdge w z := by
  simpa using adjacent_iff i w hz hz

#print axioms adjacent_iff
#print axioms across_iff
end DeckFrame
end
end Klein.Stability.Tiles.Triangulation

