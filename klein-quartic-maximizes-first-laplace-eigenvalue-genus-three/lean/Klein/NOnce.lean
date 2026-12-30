import NChart
import NUniform

/-! # The glued model covers a quotient exactly once
Suppose that points identified by the projection are at least a fixed distance apart, and that
one test point lies within that distance of every hexagon and in one hexagon only. Then
the map from the glued surface to the quotient is a bijection: the set of points with two
preimages is open and closed, and does not contain the test point. So the glued surface is
the quotient of the hyperbolic plane by the group. -/
namespace Klein.Hexagonal
open Set Metric UnitVector Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

variable {p : Marking} {T : Type}

/-! ### Charts of one size -/

def FollowsAt (c : UnitVector → T) (f : Glued p → T) (z : Glued p) (r : ℝ) : Prop :=
  ∃ (o : UnitVector) (e : ↥(ball z r) ≃ᵢ ↥(ball o r)), (∀ h : z ∈ ball z r, (e ⟨z,h⟩).val = o) ∧ ∀ w, f w.val = c (e w).val

theorem FollowsAt.recenter {c : UnitVector → T} {f : Glued p → T} {x y : Glued p} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (h : FollowsAt c f x r) (margin : R+dist y x ≤ r) : FollowsAt c f y R := by
  obtain ⟨o,e,he,k⟩ := h
  have sub : ball y R ⊆ ball x r := ball_subset_ball' margin
  let yy : ↥(ball x r) := ⟨y,sub (mem_ball_self hR)⟩
  let q := (e yy).val
  have dq : dist q o = dist y x := (congrArg (dist q) (he (mem_ball_self hr)).symm).trans (e.dist_eq yy ⟨x,mem_ball_self hr⟩)
  have sub' : ball q R ⊆ ball o r := ball_subset_ball' (by rwa [dq])
  let g : ↥(ball y R) → ↥(ball x r) := fun u => ⟨u.val,sub u.property⟩
  let f' : ↥(ball y R) → ↥(ball q R) := fun u => ⟨(e (g u)).val,by
    change dist (e (g u)) (e yy) < R
    rw [e.dist_eq]; exact u.property⟩
  have iso : Isometry f' := Isometry.of_dist_eq fun u v => e.dist_eq (g u) (g v)
  have onto : Function.Surjective f' := by
    intro w
    let ww : ↥(ball o r) := ⟨w.val,sub' w.property⟩
    have hw : (e.symm ww).val ∈ ball y R := by
      change dist (e.symm ww) yy < R
      rw [← e.dist_eq,e.apply_symm_apply]; exact w.property
    refine ⟨⟨_,hw⟩,Subtype.ext ?_⟩
    change (e (e.symm ww)).val = ww.val
    exact congrArg Subtype.val (e.apply_symm_apply ww)
  exact ⟨q,⟨Equiv.ofBijective f' ⟨iso.injective,onto⟩,iso⟩,fun _ => rfl,fun w => k (g w)⟩

theorem follows_uniform {c : UnitVector → T} {f : Glued p → T} (h : ∀ z, Follows c f z) : ∃ R > 0, ∀ z, FollowsAt c f z R := by
  have charts : ∀ x : Glued p, ∃ r > 0, FollowsAt c f x r := fun x => by
    obtain ⟨o,r,hr,e,he⟩ := h x; exact ⟨r,hr,o,e,he⟩
  choose r hr chart using charts
  obtain ⟨T,hT⟩ := isCompact_univ.elim_finite_subcover (fun x => ball x (r x/2))
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (half_pos (hr x))⟩)
  obtain ⟨R,hR,k⟩ := uniform_finite (P:=fun x : ↥T => fun t => t ≤ r x.val/2)
    (fun _ _ _ a b => a.trans b) (fun x => ⟨_,half_pos (hr x.val),le_rfl⟩)
  refine ⟨R,hR,fun y => ?_⟩
  obtain ⟨x,hx⟩ := mem_iUnion.mp (hT (mem_univ y))
  obtain ⟨xt,hy⟩ := mem_iUnion.mp hx
  have b : R ≤ r x/2 := k ⟨x,xt⟩
  exact (chart x).recenter (hr x) hR (by linarith only [b,mem_ball.mp hy])

/-! ### The plane is connected -/

def over (v : ℝ × ℝ) : UnitVector := ⟨√(1+v.1^2+v.2^2),v.1,v.2,Real.sqrt_pos.mpr (by positivity),by
  rw [Real.sq_sqrt (by positivity)]; ring⟩

theorem over_cont : Continuous over := by
  refine continuous_iff_continuousAt.mpr fun v => ?_
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  have k : Continuous fun w => pair (over w) (over v) := by unfold pair over; fun_prop
  have a : Filter.Tendsto (fun w => pair (over w) (over v)) (𝓝 v) (𝓝 1) := by
    have := k.tendsto v; rwa [UnitVector.self] at this
  rw [Metric.tendsto_nhds]
  intro ε hε
  have c : 1 < Real.cosh ε := Real.one_lt_cosh.mpr hε.ne'
  filter_upwards [a.eventually (gt_mem_nhds c)] with w hw
  rw [←cosh_dist,Real.cosh_lt_cosh] at hw
  rwa [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,←abs_of_pos hε,←abs_of_nonneg (dist_nonneg : 0 ≤ dist (over w) (over v))]

theorem over_onto (q : UnitVector) : over (q.x,q.y) = q := equal_xy rfl rfl

theorem spread_plane {P : UnitVector → Prop} {r : ℝ} (hr : 0 < r) (step : ∀ q s, P q → dist s q < r → P s)
    {q : UnitVector} (h : P q) (s : UnitVector) : P s := by
  let A : Set (ℝ × ℝ) := {v | P (over v)}
  have near (v) : over ⁻¹' ball (over v) r ∈ 𝓝 v := over_cont.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)
  have o : IsOpen A := isOpen_iff_mem_nhds.mpr fun v hv => Filter.mem_of_superset (near v) fun w hw => step _ _ hv hw
  have o' : IsOpen Aᶜ := isOpen_iff_mem_nhds.mpr fun v hv => Filter.mem_of_superset (near v) fun w hw hP =>
    hv (step _ _ hP (by rw [dist_comm]; exact hw))
  have := IsClopen.eq_univ ⟨⟨o'⟩,o⟩ (⟨(q.x,q.y),by change P _; rwa [over_onto]⟩ : A.Nonempty)
  have k : (s.x,s.y) ∈ A := this ▸ mem_univ _
  change P _ at k; rwa [over_onto] at k

/-! ### One preimage -/

/-- Identified points are carried to one another by isometries the projection does not see. -/
def Homogeneous (c : UnitVector → T) : Prop := ∀ q r, c q = c r → ∃ A : UnitVector ≃ᵢ UnitVector, A q = r ∧ ∀ t, c (A t) = c t

namespace Fit
variable {c : UnitVector → T} (F : Fit p c)

/-- Near a point over `q` there is a point over every point near `q`. -/
theorem lift_near (hom : Homogeneous c) {z : Glued p} {R : ℝ} (hR : 0 < R) (k : FollowsAt c F.fold z R) {q s : UnitVector}
    (h : F.fold z = c q) (d : dist s q < R) : ∃ w, F.fold w = c s ∧ dist w z = dist s q := by
  obtain ⟨o,e,he,k⟩ := k
  have hz : z ∈ ball z R := mem_ball_self hR
  have co : c o = c q := by rw [←h,k ⟨z,hz⟩,he hz]
  obtain ⟨A,hA,inv⟩ := hom _ _ co
  have m : A.symm s ∈ ball o R := by rw [mem_ball,←A.dist_eq,A.apply_symm_apply,hA]; exact d
  refine ⟨(e.symm ⟨_,m⟩).val,?_,?_⟩
  · rw [k,e.apply_symm_apply]; change c (A.symm s) = _
    rw [←inv,A.apply_symm_apply]
  · change dist (e.symm ⟨_,m⟩) ⟨z,hz⟩ = _
    rw [←e.dist_eq,e.apply_symm_apply]
    change dist (A.symm s) (e ⟨z,hz⟩).val = _
    rw [he hz,←A.dist_eq,A.apply_symm_apply,hA]

theorem fold_onto (hom : Homogeneous c) (q : UnitVector) : ∃ z, F.fold z = c q := by
  obtain ⟨R,hR,k⟩ := follows_uniform F.follows
  refine spread_plane (P:=fun q => ∃ z, F.fold z = c q) hR ?_ (q:=F.put 0 true base) ?_ q
  · rintro q s ⟨z,h⟩ d
    obtain ⟨w,hw,_⟩ := F.lift_near hom hR (k z) h d
    exact ⟨w,hw⟩
  · let G : UnitVector ≃ᵢ UnitVector := (frame p 0 0).trans (F.pose 0 true 0)
    let x : Raw := (0,true,seamPoint 0 0)
    refine spread_plane (P:=fun q => ∃ z, F.fold z = c q) hR ?_ (q:=F.put 0 true (view p x)) ⟨_,F.fold_point x⟩ _
    rintro q s ⟨z,h⟩ d
    obtain ⟨w,hw,_⟩ := F.lift_near hom hR (k z) h d
    exact ⟨w,hw⟩

theorem fold_one (hom : Homogeneous c) {D : ℝ} (hD : 1 < D) (gap : ∀ q r, c q = c r → q = r ∨ D ≤ pair q r)
    (o : UnitVector) (near : ∀ x : Raw, pair (F.put x.1 x.2.1 (view p x)) o < D) {v₀ : Fin 4} {b₀ : Bool}
    (alone : ∀ x : Raw, F.put x.1 x.2.1 (view p x) = o → sheet x = (v₀,b₀)) : Function.Injective F.fold := by
  obtain ⟨R,hR,k⟩ := follows_uniform F.follows
  obtain ⟨m,hm,cm⟩ : ∃ m > 0, Real.cosh m ≤ D := ⟨invCosh D,by
    by_contra h
    have := cosh_inverse hD.le
    have n : 0 ≤ invCosh D := by
      rw [invCosh]; exact Real.log_nonneg (by nlinarith [Real.sqrt_nonneg (D^2-1)])
    have : Real.cosh (invCosh D) = 1 := by rw [le_antisymm (not_lt.mp h) n,Real.cosh_zero]
    linarith,(cosh_inverse hD.le).le⟩
  let r := min R (m/2)
  have hr : 0 < r := lt_min hR (by positivity)
  intro z w e
  by_contra ne
  let P : UnitVector → Prop := fun q => ∃ z w, z ≠ w ∧ F.fold z = c q ∧ F.fold w = c q
  obtain ⟨q,hq⟩ : ∃ q, F.fold z = c q := by
    refine Quotient.inductionOn z fun x => ⟨_,F.fold_point x⟩
  have all := spread_plane (P:=P) hr (by
    rintro q s ⟨z,w,ne,hz,hw⟩ d
    obtain ⟨z',hz',dz⟩ := F.lift_near hom hR (k z) hz (d.trans_le (min_le_left _ _))
    obtain ⟨w',hw',dw⟩ := F.lift_near hom hR (k w) hw (d.trans_le (min_le_left _ _))
    refine ⟨z',w',?_,hz',hw'⟩
    rintro rfl
    obtain ⟨o,e,_,ke⟩ := k z'
    have mz : z ∈ ball z' R := by rw [mem_ball,dist_comm,dz]; exact d.trans_le (min_le_left _ _)
    have mw : w ∈ ball z' R := by rw [mem_ball,dist_comm,dw]; exact d.trans_le (min_le_left _ _)
    have eq : c (e ⟨z,mz⟩).val = c (e ⟨w,mw⟩).val := by rw [←ke,←ke]; exact hz.trans hw.symm
    rcases gap _ _ eq with h|h
    · exact ne (congrArg Subtype.val (e.injective (Subtype.ext h)))
    · have b : dist (e ⟨z,mz⟩).val (e ⟨w,mw⟩).val < m := by
        change dist (e ⟨z,mz⟩) (e ⟨w,mw⟩) < m
        rw [e.dist_eq]; change dist z w < m
        have t := dist_triangle_left z w z'
        have := d.trans_le (min_le_right R (m/2))
        linarith
      rw [←cosh_dist] at h
      have : Real.cosh (dist (e ⟨z,mz⟩).val (e ⟨w,mw⟩).val) < Real.cosh m := by
        rwa [Real.cosh_lt_cosh,abs_of_nonneg dist_nonneg,abs_of_pos hm]
      linarith) (q:=q) ⟨z,w,ne,hq,e ▸ hq⟩ o
  obtain ⟨z,w,ne,hz,hw⟩ := all
  apply ne
  revert hz hw
  refine Quotient.inductionOn₂ z w fun x y hx hy => ?_
  change (net p).point x = (net p).point y
  have at_o (x : Raw) (h : F.fold ((net p).point x) = c o) : F.put x.1 x.2.1 (view p x) = o := by
    rw [F.fold_point] at h
    exact (gap _ _ h).resolve_right (not_le.mpr (near x))
  have ex := at_o x hx
  have ey := at_o y hy
  have s := (alone x ex).trans (alone y ey).symm
  refine (sheet_injective s).mpr ?_
  obtain ⟨v,b,x⟩ := x
  obtain ⟨v',b',y⟩ := y
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj s
  have := ex.trans ey.symm
  exact (frame p v 0).injective ((orientX b).injective ((F.pose v b 0).injective this))
end Fit

/-! ### The quotient by a group -/

open Klein.Primitive.Lifted (Space upper lor)
open Klein.Fuchs

/-- The coordinate vector of a point. -/
def coord3 (q : UnitVector) : Space := (q.time,q.x,q.y)
theorem lor_coord3 (q r : UnitVector) : lor (coord3 q) (coord3 r) = pair q r := by
  simp only [lor,Klein.Primitive.Lifted.dot,coord3,pair]; ring
theorem coord3_upper (q : UnitVector) : upper (coord3 q) := ⟨(lor_coord3 q q).trans q.self,q.positive⟩
def ofSky (s : Sky) : UnitVector := ⟨s.val.1,s.val.2.1,s.val.2.2,s.property.2,by
  have := s.property.1
  simp only [lor,Klein.Primitive.Lifted.dot] at this; linarith⟩
theorem coord3_of (s : Sky) : coord3 (ofSky s) = s.val := rfl
theorem coord3_inj {q r : UnitVector} (h : coord3 q = coord3 r) : q = r :=
  equal_xy (congrArg (fun v : Space => v.2.1) h) (congrArg (fun v : Space => v.2.2) h)

/-- The isometry of the plane given by a Lorentz transformation. -/
def act {L : Lin} (h : Lorentz L) : UnitVector ≃ᵢ UnitVector where
  toFun q := ofSky ⟨L (coord3 q),(h.time _).mpr (coord3_upper q)⟩
  invFun q := ofSky ⟨L.symm (coord3 q),(h.symm.time _).mpr (coord3_upper q)⟩
  left_inv q := coord3_inj (L.symm_apply_apply _)
  right_inv q := coord3_inj (L.apply_symm_apply _)
  isometry_toFun := Isometry.of_dist_eq fun q r => by
    rw [plane_dist,plane_dist,←lor_coord3,←lor_coord3]
    exact congrArg invCosh (h.inner _ _)
theorem act_coord {L : Lin} (h : Lorentz L) (q : UnitVector) : coord3 (act h q) = L (coord3 q) := rfl

/-- The projection to the quotient by the group. -/
def proj (S : SurfaceGroup) (q : UnitVector) : S.Point := S.cls ⟨coord3 q,coord3_upper q⟩

theorem proj_eq {S : SurfaceGroup} {q r : UnitVector} : proj S q = proj S r ↔ ∃ γ : S.Δ, γ.val (coord3 q) = coord3 r := S.cls_eq
theorem proj_act {S : SurfaceGroup} (γ : S.Δ) (q : UnitVector) : proj S (act (S.lorentz _ γ.property) q) = proj S q :=
  S.cls_move γ (coord3_upper q)
theorem homogeneous (S : SurfaceGroup) : Homogeneous (proj S) := fun q r h => by
  obtain ⟨γ,e⟩ := proj_eq.mp h
  exact ⟨act (S.lorentz _ γ.property),coord3_inj e,proj_act γ⟩

/-- A glued surface that covers the quotient exactly once is the quotient. -/
def Fit.uniform {S : SurfaceGroup} (F : Fit p (proj S)) (one : Function.Injective F.fold) : Klein.Fuchs.Uniform (Glued p) S where
  map := (Equiv.ofBijective F.fold ⟨one,fun x => by
    obtain ⟨s,rfl⟩ := Quotient.exists_rep x
    exact F.fold_onto (homogeneous S) (ofSky s)⟩).symm
  bijective := Equiv.bijective _
  near s := by
    set E := Equiv.ofBijective F.fold _ with hE
    let q := ofSky s
    obtain ⟨z,fz⟩ : ∃ z, F.fold z = proj S q := ⟨E.symm (S.cls s),E.apply_symm_apply (S.cls s)⟩
    obtain ⟨o,r,hr,e,he,k⟩ := F.follows z
    have mz : z ∈ ball z r := mem_ball_self hr
    obtain ⟨A,hA,inv⟩ := homogeneous S o q (by rw [←fz,k ⟨z,mz⟩,he mz])
    refine ⟨{t : Sky | dist (ofSky t) q < r},?_,?_⟩
    · have c : Continuous fun t : Sky => lor t.val s.val := by
        unfold lor Klein.Primitive.Lifted.dot; fun_prop
      have b : lor s.val s.val < Real.cosh r := by rw [s.property.1]; exact Real.one_lt_cosh.mpr hr.ne'
      filter_upwards [(c.tendsto s).eventually (gt_mem_nhds b)] with t ht
      have : Real.cosh (dist (ofSky t) q) < Real.cosh r := by rw [cosh_dist,←lor_coord3]; exact ht
      rwa [Real.cosh_lt_cosh,abs_of_nonneg dist_nonneg,abs_of_pos hr] at this
    · have back (t : Sky) (ht : dist (ofSky t) q < r) : ∃ m : A.symm (ofSky t) ∈ ball o r, E.symm (S.cls t) = (e.symm ⟨_,m⟩).val := by
        have m : A.symm (ofSky t) ∈ ball o r := by rw [mem_ball,←A.dist_eq,A.apply_symm_apply,hA]; exact ht
        refine ⟨m,?_⟩
        rw [Equiv.symm_apply_eq]
        change _ = F.fold _
        rw [k,e.apply_symm_apply]
        change _ = proj S (A.symm (ofSky t))
        rw [←inv,A.apply_symm_apply]; rfl
      intro t ht u hu
      obtain ⟨m,h⟩ := back t ht
      obtain ⟨n,h'⟩ := back u hu
      rw [h,h']
      change Real.cosh (dist (e.symm ⟨_,m⟩) (e.symm ⟨_,n⟩)) = _
      rw [e.symm.dist_eq]
      change Real.cosh (dist (A.symm (ofSky t)) (A.symm (ofSky u))) = _
      rw [A.symm.dist_eq,cosh_dist,←lor_coord3]; rfl

#print axioms Fit.fold_one
#print axioms Fit.fold_onto
#print axioms Fit.uniform
end
end Klein.Hexagonal
