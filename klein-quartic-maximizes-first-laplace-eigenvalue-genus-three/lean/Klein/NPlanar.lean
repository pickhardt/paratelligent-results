import NMatch

/-! # The Klein quartic is the glued model
The quotient of the hyperbolic plane by the principal congruence group of the
quartic is isometric to the glued surface with all cuffs of length `8s` and all twists `s`,
`cosh s = 1/2+cos(2π/7)`. The center of the first hexagon lies within `8s` of every point of
the eight placed hexagons and in no other hexagon, so it is covered once. -/
namespace Klein.Hexagonal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000

/-! ### Points of a hexagon are no farther than its corners -/

theorem develop_lt (v : Corners) (q : UnitVector) {D : ℝ} (hD : 0 < D) (h : ∀ i, UnitVector.pair (v i) q < D) (x : Hull) :
    UnitVector.pair (develop v x) q < D := by
  have g : 1 ≤ √(gram v x x) := Real.one_le_sqrt.mpr (gram_ge v x x)
  have e : UnitVector.pair (develop v x) q = (∑ i, x.val i*UnitVector.pair (v i) q)/√(gram v x x) := by
    simp only [develop,UnitVector.pair,moment,mul_sub,Finset.sum_sub_distrib,sub_div,Finset.sum_div,Finset.sum_mul]
    congr 1
    · congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  have ex : ∃ i ∈ Finset.univ, x.val i*UnitVector.pair (v i) q < x.val i*D := by
    by_contra n
    push_neg at n
    have z (i) : x.val i = 0 := by
      have a := x.property.1 i
      have b := n i (Finset.mem_univ i)
      by_contra ne
      have p : 0 < x.val i := lt_of_le_of_ne a (Ne.symm ne)
      exact absurd (mul_lt_mul_of_pos_left (h i) p) (not_lt.mpr b)
    have := x.property.2; simp [z] at this
  have s : ∑ i, x.val i*UnitVector.pair (v i) q < D := by
    calc _ < ∑ i, x.val i*D := Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (h i).le (x.property.1 i)) ex
      _ = D := by rw [←Finset.sum_mul,x.property.2,one_mul]
  rw [e,div_lt_iff₀ (by linarith)]; nlinarith

theorem develop_single (v : Corners) (i : Fin 6) {x : Hull} (h : x.val = Pi.single i 1) : develop v x = v i := by
  have m (f : UnitVector → ℝ) : moment v x.val f = f (v i) := by simp [moment,h,Pi.single_apply]
  have g : gram v x x = 1 := by rw [gram_moments,m,m,m]; exact (v i).self
  apply equal_xy <;> simp only [develop,m,g,Real.sqrt_one,div_one]

theorem rim_start (j : Fin 3) (a : ℝ) : (rim j a 0).val = Pi.single (2*(j.val : Fin 6)) 1 := by
  simp [rim,onEdge]
theorem rim_finish (j : Fin 3) {a : ℝ} (h : 0 < a) : (rim j a a).val = Pi.single (2*(j.val : Fin 6)+1) 1 := by
  have := (Real.sinh_pos_iff.mpr h).ne'
  simp [rim,onEdge,this]

end
end Klein.Hexagonal

namespace Klein.Order
open Stability.Tiles.Triangulation
open Klein.Primitive Klein.Primitive.Lifted Klein.Fuchs
open Klein.Primitive.Lifted.Darts.Project (det3)
open Klein.Hexagonal (coord3 coord3_inj coord3_upper lor_coord3 ofSky proj UnitVector reference support width edgeAt orientX flipX frame Fit Hull corners tile Raw view sheet Glued develop_lt develop_single rim_start rim_finish)
open Quat hiding scale
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

/-! ### The corners of the eight hexagons -/

def toeQ (v : Fin 4) (b : Bool) (j : Fin 3) : Quat :=
  Quat.scale ⟨0,3,1⟩ (normal v b (j+1))+Quat.scale ⟨2,3,1⟩ (normal v b j)

theorem toe_eq (v b j) : Kf⁻¹ • (toeQ v b j).v3 = lay v b j (C,-(sg b*S),0) := by
  have k := S_pos.ne'
  have k' := Kf_pos.ne'
  obtain ⟨n1,_,n0⟩ := nr_coords v b j
  have u (i) : (normal v b i).v3 = (-(2*S)) • nr v b i := by
    rw [nr,smul_smul]; rw [show -(2*S)*-(2*S)⁻¹ = 1 by field_simp,one_smul]
  have a : (⟨0,3,1⟩ : Int3).real = 2*C-2 := by rw [hC]; simp only [Int3.real]; push_cast; ring
  have b' : (⟨2,3,1⟩ : Int3).real = 2*C := by rw [hC]; simp only [Int3.real]; push_cast; ring
  have t : (toeQ v b j).v3 = Kf • lay v b j (C,-(sg b*S),0) := by
    rw [v3,toeQ,mat_add,mat_scale,mat_scale,vec_add,vec_smul,vec_smul,a,b']
    change (2*C-2) • (normal v b (j+1)).v3+(2*C) • (normal v b j).v3 = _
    rw [u,u,n1,n0,←map_smul,←map_smul,←map_smul,←map_smul,←map_add,←map_smul]
    congr 1
    ext <;> simp only [Kf,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    · ring
    · ring
    · linear_combination 4*S*hcd
  rw [t,smul_smul,inv_mul_cancel₀ k',one_smul]

/-! ### The test point -/

def seed : Quat := heel 0 true 0+heel 0 true 1+heel 0 true 2
def seedN : Int3 := -(seed*seed).trace
theorem seed_trace : seed.trace = ⟨0,0,0⟩ := by decide +kernel
theorem seed_norm : (seed*seed).trace = -seedN := by decide +kernel
theorem seed_pos : 0 < seedN.low ∧ 0 < seed.time2.low := by decide +kernel

def Nn : ℝ := seedN.real/2
theorem Nn_pos : 0 < Nn := by have := Int3.pos seed_pos.1; unfold Nn; linarith
theorem seed_lor : lor seed.v3 seed.v3 = Nn := by
  rw [v3_two seed_trace seed_trace seed_norm,Int3.real_neg,neg_neg]; rfl

def center : UnitVector := ofSky ⟨(√Nn)⁻¹ • seed.v3,by
  have r := Real.sqrt_pos.mpr Nn_pos
  constructor
  · rw [lor_smul,seed_lor]
    have := Real.mul_self_sqrt Nn_pos.le
    field_simp; nlinarith
  · change 0 < (√Nn)⁻¹*seed.v3.1
    rw [v3_time]
    have := Int3.pos seed_pos.2
    exact mul_pos (inv_pos.mpr r) (by linarith)⟩
theorem center_coord : coord3 center = (√Nn)⁻¹ • seed.v3 := rfl

/-- `16 (D² K² N - x²)` for `D = cosh 8s`, and `x` the product with a corner. -/
def room (q : Quat) : Int3 :=
  let D : Int3 := ⟨2,3,1⟩*⟨2,3,1⟩+⟨-2,0,0⟩
  D*D*⟨384,1072,488⟩*seedN+ -(⟨4,0,0⟩*((q*seed).trace*(q*seed).trace))
theorem corner_trace : ∀ v b j, (toeQ v b j).trace = ⟨0,0,0⟩ := by decide +kernel
theorem corner_room : ∀ v b j, 0 < (room (heel v b j)).low ∧ 0 < (room (toeQ v b j)).low := by decide +kernel

theorem corner_near {q : Quat} (hq : q.trace = ⟨0,0,0⟩) (h : 0 < (room q).low) :
    lor (Kf⁻¹ • q.v3) (coord3 center) < 2*C^2-1 := by
  have r := Real.sqrt_pos.mpr Nn_pos
  have k := Kf_pos
  have c1 := C_big
  have p := Int3.pos h
  have b' : (⟨2,3,1⟩ : Int3).real = 2*C := by rw [hC]; simp only [Int3.real]; push_cast; ring
  have f2 : (⟨384,1072,488⟩ : Int3).real = 2*Kf^2 := by
    rw [Kf_sq,hC]; simp only [Int3.real]; push_cast
    linear_combination -(2*(4*Hurwitz.eta^3+32*Hurwitz.eta^2+104*Hurwitz.eta+192))*Int3.root
  have s : seedN.real = 2*Nn := by unfold Nn; ring
  have m2 : (⟨-2,0,0⟩ : Int3).real = -2 := by simp [Int3.real]
  have m4 : (⟨4,0,0⟩ : Int3).real = 4 := by simp [Int3.real]
  simp only [room,Int3.real_add,Int3.real_mul,Int3.real_neg,b',f2,s,m2,m4] at p
  rw [center_coord,lor_smul,v3_two hq seed_trace rfl]
  set x := (q*seed).trace.real
  have D : 0 < 2*C^2-1 := by nlinarith
  have z : -x/2 < (2*C^2-1)*(Kf*√Nn) := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    have : (√Nn)^2 = Nn := Real.sq_sqrt Nn_pos.le
    calc (-x/2)^2 = x^2/4 := by ring
      _ < (2*C^2-1)^2*Kf^2*Nn := by nlinarith
      _ = _ := by rw [mul_pow,mul_pow,this]; ring
  rw [←_root_.mul_inv,inv_mul_lt_iff₀ (by positivity)]
  linarith

theorem corners_ref (v : Fin 4) : corners (width reference) v = tile hl hl hl := by
  unfold corners; rw [width_ref,width_ref,width_ref]

theorem put_corner (v b) (i : Fin 6) : UnitVector.pair (fit.put v b (corners (width reference) v i)) center < 2*C^2-1 := by
  have odd : ∀ i : Fin 6, ∃ j : Fin 3, i = 2*(j.val : Fin 6) ∨ i = 2*(j.val : Fin 6)+1 := by decide
  obtain ⟨j,rfl|rfl⟩ := odd i
  · have a := Fit.frame_rim (p:=reference) v j (t:=0) (by rw [width_ref]; exact ⟨le_rfl,hl_pos.le⟩)
    rw [develop_single _ _ (rim_start j _)] at a
    have : coord3 (fit.put v b (corners (width reference) v (2*(j.val : Fin 6)))) = Kf⁻¹ • (heel v b j).v3 := by
      rw [fit.put_eq v b j,a]
      change coord3 (pose v b j _) = ft v b j
      rw [←lay_base,Klein.Hexagonal.orientX_axis,pose_coord]
      congr 1; cases b <;> simp [Klein.Hexagonal.signed,UnitVector.east,UnitVector.base,Klein.Primitive.Lifted.base]
    rw [←lor_coord3,this]; exact corner_near (heel_trace v b j) (corner_room v b j).1
  · have a := Fit.frame_rim (p:=reference) v j (t:=hl) (by rw [width_ref]; exact ⟨hl_pos.le,le_rfl⟩)
    rw [width_ref,develop_single _ _ (rim_finish j hl_pos)] at a
    have : coord3 (fit.put v b (corners (width reference) v (2*(j.val : Fin 6)+1))) = Kf⁻¹ • (toeQ v b j).v3 := by
      rw [fit.put_eq v b j,a,toe_eq]
      change coord3 (pose v b j _) = _
      rw [Klein.Hexagonal.orientX_axis,pose_coord]
      congr 1; cases b <;> simp [Klein.Hexagonal.signed,UnitVector.east,UnitVector.base,sg,C,S]
    rw [←lor_coord3,this]; exact corner_near (corner_trace v b j) (corner_room v b j).2

theorem center_near (x : Raw) : UnitVector.pair (fit.put x.1 x.2.1 (view reference x)) center < 2*C^2-1 := by
  obtain ⟨v,b,x⟩ := x
  let G : UnitVector ≃ᵢ UnitVector := ((frame reference v 0).trans (orientX b)).trans (fit.pose v b 0)
  have g (q) : UnitVector.pair (G q) center = UnitVector.pair q (G.symm center) := by
    rw [←Klein.Hexagonal.cosh_dist,←Klein.Hexagonal.cosh_dist,←G.symm.dist_eq,G.symm_apply_apply]
  change UnitVector.pair (G (Klein.Hexagonal.develop _ x)) center < _
  rw [g]
  refine develop_lt _ _ (by nlinarith [C_big]) (fun i => ?_) x
  rw [←g]; exact put_corner v b i

/-! ### The test point lies in one hexagon -/

theorem out_cuff : ∀ v b, v ≠ 0 → 0 < ((seed*normal v b 0).trace).low := by decide +kernel
theorem out_seam : 0 < (-(heel 0 false 0*seed*normal 0 false 0).trace).low := by decide +kernel

theorem center_alone (x : Raw) (h : fit.put x.1 x.2.1 (view reference x) = center) : sheet x = (0,true) := by
  obtain ⟨v,b,x⟩ := x
  change fit.put v b (view reference (v,b,x)) = center at h
  set q := view reference (v,b,x) with hq
  have pos (k : Fin 6) : 0 ≤ support hl hl hl k q := by
    have := Klein.Hexagonal.support_develop_nonneg hl_pos hl_pos hl_pos k x
    rw [hq]; change 0 ≤ support hl hl hl k (Klein.Hexagonal.develop (corners (width reference) v) x); rwa [corners_ref]
  have c : 0 < (√Nn)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr Nn_pos)
  have s := S_pos
  have k := Kf_pos
  by_cases hv : v = 0
  · subst hv
    cases b
    · exfalso
      have p := pos (2*((0:Fin 3).val : Fin 6)-1)
      have x0 : (frame reference 0 0 q).x = support hl hl hl (2*((0:Fin 3).val : Fin 6)-1) q := by
        rw [frame_ref]; exact Klein.Hexagonal.cuff_frame_x hl_pos hl_pos hl_pos 0 q
      rw [←x0] at p
      have w : coord3 center = lay 0 false 0 ((frame reference 0 0 q).time,(frame reference 0 0 q).x,(frame reference 0 0 q).y) := by
        rw [←h]; change coord3 (pose 0 false 0 (flipX (frame reference 0 0 q))) = _
        rw [pose_coord]; change lay 0 false 0 (_,- -(frame reference 0 0 q).x,_) = _; rw [neg_neg]; rfl
      have d : det3 (ft 0 false 0) (coord3 center) (nr 0 false 0) = (frame reference 0 0 q).x := by
        rw [w,←lay_base,←lay_e2,(lay_lorentz _ _ _).volume]; simp [det3,Klein.Primitive.Lifted.det,Klein.Primitive.Lifted.base,e2]
      rw [center_coord,ft,nr,det3_smul,v3_three (heel_trace _ _ _) seed_trace (normal_trace _ _ _) rfl] at d
      have o := Int3.pos out_seam
      rw [Int3.real_neg] at o
      have a : 0 < Kf⁻¹*(√Nn)⁻¹*(2*S)⁻¹ := by positivity
      nlinarith
    · rfl
  · exfalso
    have p := pos (2*((0:Fin 3).val : Fin 6))
    rw [←placed v b 0 q 0] at p
    change 0 ≤ -lor (coord3 (fit.put v b q)) _ at p
    rw [h,center_coord,nr,lor_smul,v3_two seed_trace (normal_trace _ _ _) rfl] at p
    have o := Int3.pos (out_cuff v b hv)
    have a : 0 < (√Nn)⁻¹*(2*S)⁻¹ := by positivity
    nlinarith

/-- The Klein quartic, the quotient of the hyperbolic plane by its group, is the glued model. -/
def glued_quartic : Klein.Fuchs.Uniform (Glued reference) quartic :=
  fit.uniform (fit.fold_one (Klein.Hexagonal.homogeneous quartic) (D:=2*C^2-1) (by nlinarith [C_big])
    quartic_gap center center_near center_alone)

#print axioms glued_quartic
end
end Klein.Order
