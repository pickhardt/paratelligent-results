import NPlanar
import MTrivialize
import NModel

/-! # The systole of the Klein quartic
The hyperbolic plane covers the glued model, and the group of the quartic is the group of the
covering. A loop shorter than `8s` lifts to a path whose ends are identified by the
group and closer than its least displacement. So the ends agree, and the loop is
contractible because the plane is. -/
namespace Klein.Hexagonal
open Set Metric UnitVector Topology Klein.Fuchs
open scoped unitInterval
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

/-! ### The plane is contractible -/

def under (q : UnitVector) : ℝ × ℝ := (q.x,q.y)
theorem under_cont : Continuous under := by
  have t : Continuous fun q : UnitVector => q.time := by
    have := continuous_plane_pair base; simpa [pair,base] using this
  have s := (Real.sinh_pos_iff.mpr one_pos).ne'
  have x : Continuous fun q : UnitVector => q.x := by
    have := (((continuous_const (y:=Real.cosh 1)).mul t).sub (continuous_plane_pair (east 1 base))).div_const (Real.sinh 1)
    refine this.congr fun q => ?_
    simp only [pair,east,base]; field_simp; ring
  have y : Continuous fun q : UnitVector => q.y := by
    have := (((continuous_const (y:=Real.cosh 1)).mul t).sub (continuous_plane_pair (north 1 base))).div_const (Real.sinh 1)
    refine this.congr fun q => ?_
    simp only [pair,north,east,swap,base]; field_simp; ring
  exact x.prodMk y
def flatten : UnitVector ≃ₜ ℝ × ℝ where
  toFun := under
  invFun := over
  left_inv := over_onto
  right_inv _ := rfl
  continuous_toFun := under_cont
  continuous_invFun := over_cont
instance : ContractibleSpace UnitVector := flatten.contractibleSpace

/-! ### The covering of the glued surface -/

variable {p : Marking} {S : SurfaceGroup} (F : Fit p (proj S)) (one : Function.Injective F.fold)

namespace Fit

/-- The point of the glued surface under a point of the plane. -/
def down (q : UnitVector) : Glued p := (F.fold_onto (homogeneous S) q).choose
theorem fold_down (q : UnitVector) : F.fold (F.down q) = proj S q := (F.fold_onto (homogeneous S) q).choose_spec

include one in
theorem down_iff {q r : UnitVector} : F.down q = F.down r ↔ proj S q = proj S r := by
  rw [←F.fold_down,←F.fold_down]; exact one.eq_iff.symm

include one in
/-- On balls of one size the covering preserves distances and is onto. -/
theorem down_local : ∃ R > 0, (∀ q s, dist s q < R → dist (F.down s) (F.down q) = dist s q) ∧
    ∀ q w, dist w (F.down q) < R → ∃ s, F.down s = w ∧ dist s q = dist w (F.down q) := by
  obtain ⟨R,hR,k⟩ := follows_uniform F.follows
  refine ⟨R,hR,fun q s d => ?_,fun q w d => ?_⟩
  · obtain ⟨w,hw,e⟩ := F.lift_near (homogeneous S) hR (k _) (F.fold_down q) d
    rw [←e,show F.down s = w from one ((F.fold_down s).trans hw.symm)]
  · obtain ⟨o,e,he,h⟩ := k (F.down q)
    have hz : F.down q ∈ ball (F.down q) R := mem_ball_self hR
    obtain ⟨A,hA,inv⟩ := homogeneous S o q (by
      rw [←F.fold_down q]; exact ((h ⟨_,hz⟩).trans (congrArg _ (he hz))).symm)
    refine ⟨A (e ⟨w,d⟩).val,one ?_,?_⟩
    · rw [F.fold_down,inv]; exact (h ⟨w,d⟩).symm
    · have a : dist (A (e ⟨w,d⟩).val) (A o) = dist w (F.down q) := by
        rw [A.dist_eq]; exact (congrArg (dist (e ⟨w,d⟩).val) (he hz)).symm.trans (e.dist_eq ⟨w,d⟩ ⟨_,hz⟩)
      rwa [hA] at a

include one in
theorem down_cont : Continuous F.down := by
  obtain ⟨R,hR,h,_⟩ := F.down_local one
  refine Metric.continuous_iff.mpr fun q ε hε => ⟨min ε R,lt_min hε hR,fun s d => ?_⟩
  rw [h q s (d.trans_le (min_le_right _ _))]; exact d.trans_le (min_le_left _ _)

include one in
theorem down_open : IsOpenMap F.down := by
  obtain ⟨R,hR,_,h⟩ := F.down_local one
  intro U hU
  refine Metric.isOpen_iff.mpr ?_
  rintro _ ⟨q,hq,rfl⟩
  obtain ⟨ε,hε,k⟩ := Metric.isOpen_iff.mp hU q hq
  refine ⟨min ε R,lt_min hε hR,fun w hw => ?_⟩
  obtain ⟨s,rfl,d⟩ := h q w (lt_of_lt_of_le hw (min_le_right _ _))
  exact ⟨s,k (by rw [mem_ball,d]; exact lt_of_lt_of_le hw (min_le_left _ _)),rfl⟩

include one in
theorem down_onto : Function.Surjective F.down := fun z => by
  refine Quotient.inductionOn z fun x => ⟨F.put x.1 x.2.1 (view p x),one ?_⟩
  exact (F.fold_down _).trans (F.fold_point x).symm

include one in
/-- The plane covers the glued surface if the group acts freely. -/
theorem covering (free : ∀ γ : S.Δ, ∀ q : UnitVector, γ.val (coord3 q) = coord3 q → γ = 1) : IsCoveringMap F.down := by
  let move : S.Δ → UnitVector → UnitVector := fun γ q => act (S.lorentz _ γ.property) q
  have mc (γ : S.Δ) (q) : coord3 (move γ q) = γ.val (coord3 q) := rfl
  refine Klein.RelativeLift.covering move (fun γ => (act _).continuous) (fun q => coord3_inj rfl) (fun g h q => coord3_inj rfl)
    (fun g q => (F.down_iff one).mpr (proj_act g q)) (fun q g h e => ?_) (fun {q r} e => ?_) (F.down_onto one) (F.down_cont one) (F.down_open one) (fun q => ?_)
  · have e' : g.val (coord3 q) = h.val (coord3 q) := congrArg coord3 e
    have := free (h⁻¹*g) q (by
      change h.val.symm (g.val (coord3 q)) = _
      rw [e',ContinuousLinearEquiv.symm_apply_apply])
    exact (inv_mul_eq_one.mp this).symm
  · obtain ⟨γ,h⟩ := proj_eq.mp ((F.down_iff one).mp e)
    exact ⟨γ,coord3_inj h⟩
  · obtain ⟨R,hR,h,_⟩ := F.down_local one
    refine ⟨ball q (R/2),isOpen_ball,mem_ball_self (by positivity),fun s hs t ht e => ?_⟩
    have d : dist s t < R := by linarith [dist_triangle_right s t q,mem_ball.mp hs,mem_ball.mp ht]
    have := h t s d
    rw [e,dist_self] at this
    exact dist_eq_zero.mp this.symm

include one in
/-- A lifted path joins points no farther apart than the length of the path. -/
theorem lift_short (Γ : C(I,UnitVector)) : edist (Γ 0) (Γ 1) ≤ eVariationOn (fun t => F.down (Γ t)) univ := by
  obtain ⟨R,hR,h,_⟩ := F.down_local one
  obtain ⟨δ,hδ,u⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous Γ.continuous) R hR
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hδ
  let m : ℝ := n+1
  have hm : 0 < m := by positivity
  let v : ℕ → I := fun i => ⟨min (i/m) 1,le_min (by positivity) zero_le_one,min_le_right _ _⟩
  have mono : Monotone v := fun i j k => by
    change min ((i:ℝ)/m) 1 ≤ min ((j:ℝ)/m) 1
    have : (i:ℝ) ≤ j := by exact_mod_cast k
    gcongr
  have v0 : v 0 = 0 := Subtype.ext (by simp [v])
  have v1 : v (n+1) = 1 := Subtype.ext (by
    change min (((n+1:ℕ):ℝ)/m) 1 = 1
    rw [show ((n+1:ℕ):ℝ) = m by push_cast; rfl,div_self hm.ne',min_self])
  have step (i : ℕ) : edist (Γ (v i)) (Γ (v (i+1))) = edist (F.down (Γ (v (i+1)))) (F.down (Γ (v i))) := by
    have d : dist (v (i+1)) (v i) < δ := by
      refine lt_of_le_of_lt ?_ hn
      rw [Subtype.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (v i).val ≤ (v (i+1)).val from mono (Nat.le_succ i)))]
      change min (((i+1:ℕ):ℝ)/m) 1-min ((i:ℝ)/m) 1 ≤ 1/((n:ℝ)+1)
      have e : ((i+1:ℕ):ℝ)/m = i/m+1/m := by push_cast; ring
      have p : 0 < 1/m := by positivity
      rw [e]; change _ ≤ 1/m
      rcases min_cases ((i:ℝ)/m) 1 with a|a <;> rcases min_cases ((i:ℝ)/m+1/m) 1 with b|b <;> linarith [a.1,a.2,b.1,b.2]
    rw [edist_comm,edist_dist,edist_dist,h _ _ (u d)]
  calc edist (Γ 0) (Γ 1) = edist (Γ (v 0)) (Γ (v (n+1))) := by rw [v0,v1]
    _ ≤ ∑ i ∈ Finset.range (n+1), edist (Γ (v i)) (Γ (v (i+1))) := edist_le_range_sum_edist (fun i => Γ (v i)) _
    _ = ∑ i ∈ Finset.range (n+1), edist (F.down (Γ (v (i+1)))) (F.down (Γ (v i))) := Finset.sum_congr rfl fun i _ => step i
    _ ≤ _ := eVariationOn.sum_le (f:=fun t => F.down (Γ t)) (n+1) mono (fun _ => mem_univ _)

include one in
/-- If identified points are at least `L` apart, every essential loop has length at least `L`. -/
theorem essential_long (free : ∀ γ : S.Δ, ∀ q : UnitVector, γ.val (coord3 q) = coord3 q → γ = 1) {L : ℝ}
    (gap : ∀ q r, proj S q = proj S r → q = r ∨ L ≤ dist q r) : KleinMap.SystolicBound (Glued p) L := by
  intro x a ess
  by_contra short
  apply ess
  have cov := F.covering one free
  obtain ⟨e,rfl⟩ := F.down_onto one x
  obtain ⟨Γ,hΓ,h0⟩ := cov.exists_path_lifts (a : C(I,Glued p)) e a.source
  have f (t : I) : F.down (Γ t) = a t := congrFun hΓ t
  have h1 : Γ 1 = e := by
    have eq : proj S (Γ 0) = proj S (Γ 1) := (F.down_iff one).mp (by rw [f,f,a.source,a.target])
    rcases gap _ _ eq with h|h
    · rw [←h,h0]
    · exfalso; apply short
      refine le_trans ?_ (le_trans (F.lift_short one Γ) (le_of_eq (congrArg (fun g => eVariationOn g univ) (funext f))))
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal h
  let b : Path e e := ⟨Γ,h0,h1⟩
  have k : (b.map (F.down_cont one)).Homotopic ((Path.refl e).map (F.down_cont one)) :=
    (SimplyConnectedSpace.paths_homotopic b (Path.refl e)).map ⟨F.down,F.down_cont one⟩
  have ea : b.map (F.down_cont one) = a := Path.ext (funext f)
  rw [ea] at k
  exact k
end Fit

/-! ### The quartic -/

theorem quartic_free (γ : Klein.Order.quartic.Δ) (q : UnitVector) (h : γ.val (coord3 q) = coord3 q) : γ = 1 := by
  obtain ⟨L,m,hm,e⟩ := γ
  change L (coord3 q) = _ at h
  apply Subtype.ext
  change L = 1
  refine ContinuousLinearEquiv.ext (funext fun p => ?_)
  rw [e]
  rcases Klein.Order.trace_gap hm with t|t
  · exact t p
  · exfalso
    have d := Klein.Order.ad_displace hm.1 (coord3_upper q)
    rw [←e,h,(coord3_upper q).1] at d
    have : 1 < Real.cosh (4*scale) := Real.one_lt_cosh.mpr (mul_pos four_pos scale_pos).ne'
    nlinarith

theorem quartic_single : Function.Injective Klein.Order.fit.fold :=
  Klein.Order.fit.fold_one (homogeneous _) (D:=2*Klein.Order.C^2-1) (by nlinarith [Klein.Order.C_big])
    Klein.Order.quartic_gap Klein.Order.center Klein.Order.center_near Klein.Order.center_alone

/-- The hyperbolic plane is the universal covering of the glued model of the quartic. -/
theorem quartic_covering : IsCoveringMap Klein.Order.fit.down := Klein.Order.fit.covering quartic_single quartic_free

/-- The systole of the Klein quartic is at least `8 arcosh (1/2+cos(2π/7))`. -/
theorem klein_systole : Poisson.KleinSystole := by
  have s : invCosh (1/2+Real.cos (2*Real.pi/7)) = scale := by rw [←polygon]; exact inverse_cosh scale_pos.le
  unfold Poisson.KleinSystole
  rw [s]
  refine Klein.Order.fit.essential_long quartic_single quartic_free fun q r h => ?_
  rcases Klein.Order.quartic_gap q r h with e|e
  · exact .inl e
  · right
    have two : 2*Real.cosh (4*scale)^2-1 = Real.cosh (8*scale) := by
      rw [show 8*scale = 2*(4*scale) by ring,Real.cosh_two_mul]; linarith [Real.cosh_sq_sub_sinh_sq (4*scale)]
    rw [two,←cosh_dist,Real.cosh_le_cosh,abs_of_nonneg dist_nonneg,abs_of_pos (mul_pos (by norm_num) scale_pos)] at e
    exact e

#print axioms quartic_covering
#print axioms klein_systole
end
end Klein.Hexagonal
