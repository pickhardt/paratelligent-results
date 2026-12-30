import NFit

/-! # The quartic is the glued model: the fit
The frames along the cuffs form a `Fit` for the projection to the quotient by the group of the quartic. -/
namespace Klein.Order
open Stability.Tiles.Triangulation
open Klein.Primitive Klein.Primitive.Lifted Klein.Fuchs
open Klein.Primitive.Lifted.Darts.Project (det3)
open Klein.Hexagonal (scale scale_pos crossing coord3 coord3_inj act act_coord proj proj_act proj_eq UnitVector reference support width shift edgeAt orientX flipX shiftEast collarTurn frame Fit origin target)
open Quat hiding scale
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

/-! ### One placement of each hexagon -/

theorem frame_ref (v : Fin 4) (j : Fin 3) : frame reference v j = Klein.Hexagonal.cuffFrame hl hl hl j := by
  unfold frame; rw [width_ref,width_ref,width_ref]

theorem placed (v b j) (q : UnitVector) (k : Fin 3) :
    -lor (coord3 (pose v b j (orientX b (frame reference v j q)))) (nr v b k) = support hl hl hl (2*(k.val : Fin 6)) q := by
  have s0 := S_pos.ne'
  rw [frame_ref]
  set r := Klein.Hexagonal.cuffFrame hl hl hl j q with hr
  have x : r.x = support hl hl hl (2*(j.val : Fin 6)-1) q := Klein.Hexagonal.cuff_frame_x hl_pos hl_pos hl_pos j q
  have y : r.y = support hl hl hl (2*(j.val : Fin 6)) q := Klein.Hexagonal.cuff_frame_y hl hl hl j q
  have t : S*r.time = support hl hl hl (2*(j.val : Fin 6)+1) q+C*r.x := by
    have := Klein.Hexagonal.cuff_frame_end hl hl hl j q
    rw [show ![hl,hl,hl] j = hl by fin_cases j <;> rfl] at this
    rw [←this]; change _ = Real.sinh hl*r.time-Real.cosh hl*r.x+C*r.x
    unfold S C; ring
  have w : coord3 (pose v b j (orientX b r)) = lay v b j (r.time,-(sg b*r.x),r.y) := by
    rw [pose_coord]; cases b
    · change lay v false j (r.time,- -r.x,r.y) = _; simp [sg]
    · change lay v true j (r.time,-r.x,r.y) = _; simp [sg]
  have g2 : sg b*sg b = 1 := by cases b <;> norm_num [sg]
  rw [w]
  obtain ⟨n1,n2,n0⟩ := nr_coords v b j
  obtain ⟨h2,h1⟩ := hexagon_sides j q
  have cases3 : ∀ j k : Fin 3, k = j ∨ k = j+1 ∨ k = j+2 := by decide
  rcases cases3 j k with rfl|rfl|rfl
  · rw [n0,(lay_lorentz v b _).inner,←y]; simp [lor,Klein.Primitive.Lifted.dot]
  · rw [n1,(lay_lorentz v b _).inner]
    apply mul_left_cancel₀ s0
    rw [h1,←x,←y]
    simp only [lor,Klein.Primitive.Lifted.dot]
    linear_combination sd*C*t-sd*r.x*hS-S^2*sd*r.x*g2
  · rw [n2,(lay_lorentz v b _).inner]
    apply mul_left_cancel₀ s0
    rw [h2,←x,←y]
    simp only [lor,Klein.Primitive.Lifted.dot]
    linear_combination sd*t

theorem normals_span (v b) {w w' : Space} (h : ∀ k, lor w (nr v b k) = lor w' (nr v b k)) : w = w' := by
  obtain ⟨u,rfl⟩ := (lay v b 0).surjective w
  obtain ⟨u',rfl⟩ := (lay v b 0).surjective w'
  obtain ⟨n1,n2,n0⟩ := nr_coords v b 0
  have a := h 0; have b' := h (0+1); have c := h (0+2)
  rw [n0,(lay_lorentz v b 0).inner,(lay_lorentz v b 0).inner] at a
  rw [n1,(lay_lorentz v b 0).inner,(lay_lorentz v b 0).inner] at b'
  rw [n2,(lay_lorentz v b 0).inner,(lay_lorentz v b 0).inner] at c
  simp only [lor,Klein.Primitive.Lifted.dot] at a b' c
  have y : u.2.2 = u'.2.2 := by linarith
  have t : u.1 = u'.1 := mul_right_cancel₀ sd_pos.ne' (by rw [y] at c; linarith)
  have x : u.2.1 = u'.2.1 := by
    rw [y,t] at b'
    have g : sg b*(sd*S) ≠ 0 := mul_ne_zero (by cases b <;> norm_num [sg]) (mul_pos sd_pos S_pos).ne'
    exact mul_right_cancel₀ g (by linarith)
  congr 1; exact Prod.ext t (Prod.ext x y)

/-! ### Seams, turns and gluings -/

theorem ad_smul (m : SplitMatrix) (r : ℝ) (p : Space) : ad m (r • p) = r • ad m p := by
  ext <;> simp [ad,vec,pure3,Matrix.mul_apply,Fin.sum_univ_two,Matrix.adjugate_fin_two] <;> ring

/-- An element of the group carries one frame to another. -/
theorem carried {m : Quat} (hm : m.mat ∈ KSV.principalGroup) {L M : Lin} (hL : Lorentz L) (hM : Lorentz M)
    (a : ad m.mat (L Lifted.base) = M Lifted.base) (b : ad m.mat (L e2) = M e2) (q : UnitVector) :
    proj quartic (act hL q) = proj quartic (act hM q) := by
  refine proj_eq.mpr ⟨⟨_,quartic_mem hm⟩,?_⟩
  change adLin m.mat hm.1 (L (coord3 q)) = M (coord3 q)
  exact frame_unique (L:=L.trans (adLin m.mat hm.1)) (hL.trans (adLin_lorentz _ hm.1)) hM a b _

theorem side_ok (v j) (q : UnitVector) : proj quartic (pose v true j q) = proj quartic (pose v false j q) := by
  obtain ⟨n,f⟩ := side_table v j
  refine carried (seam_mem v (j+2)) (lay_lorentz _ _ _) (lay_lorentz _ _ _) ?_ ?_ (flipX q)
  · rw [lay_base,lay_base,ft,ft,ad_smul,v3_ad,f]
  · rw [lay_e2,lay_e2,nr,nr,ad_smul,v3_ad,n]

def boostLin (d : ℝ) : Lin := LinearEquiv.toContinuousLinearEquiv
  { toFun := boost d
    invFun := boost (-d)
    map_add' := fun p q => by ext <;> simp [boost] <;> ring
    map_smul' := fun r p => by ext <;> simp [boost] <;> ring
    left_inv := fun p => by rw [boost_add,neg_add_cancel,boost_zero]
    right_inv := fun p => by rw [boost_add,add_neg_cancel,boost_zero] }
theorem boostLin_apply (d : ℝ) (p : Space) : boostLin d p = boost d p := rfl
theorem boostLin_lorentz (d : ℝ) : Lorentz (boostLin d) := by
  have q := Real.cosh_sq_sub_sinh_sq d
  have inner (p r : Space) : lor (boostLin d p) (boostLin d r) = lor p r := by
    rw [boostLin_apply,boostLin_apply]; simp only [lor,boost,Klein.Primitive.Lifted.dot]
    linear_combination (p.1*r.1-p.2.1*r.2.1)*q
  have time (d : ℝ) (p : Space) (h : upper p) : 0 < (boost d p).1 := by
    have a := h.1; have b := h.2
    simp only [lor,Klein.Primitive.Lifted.dot] at a
    have s : |p.2.1| < p.1 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg p.2.2]) b.le
    have r : |Real.sinh d| < Real.cosh d := abs_lt_of_sq_lt_sq (by linarith [Real.cosh_sq_sub_sinh_sq d]) (Real.cosh_pos d).le
    have := mul_lt_mul'' r s (abs_nonneg _) (abs_nonneg _)
    rw [←abs_mul] at this
    change 0 < Real.cosh d*p.1+Real.sinh d*p.2.1
    linarith [neg_abs_le (Real.sinh d*p.2.1)]
  refine ⟨fun p => ⟨fun h => ?_,fun h => ⟨(inner p p).trans h.1,time d p h⟩⟩,inner,fun p r s => ?_⟩
  · have := time (-d) _ h
    rw [boostLin_apply,boost_add,neg_add_cancel,boost_zero] at this
    exact ⟨(inner p p).symm.trans h.1,this⟩
  · rw [boostLin_apply,boostLin_apply,boostLin_apply]
    simp only [det3,Klein.Primitive.Lifted.det,boost]
    linear_combination (p.1*(r.2.1*s.2.2-r.2.2*s.2.1)-r.1*(p.2.1*s.2.2-p.2.2*s.2.1)+s.1*(p.2.1*r.2.2-p.2.2*r.2.1))*q

theorem turn_len : ∀ v b j, (cuff v b j*heel v b j*(cuff v b j).adj*heel v b j).trace = ⟨-9876,-27672,-12304⟩ := by decide +kernel
theorem turned_trace : ∀ v b j, (cuff v b j*heel v b j*(cuff v b j).adj).trace = ⟨0,0,0⟩ := by decide +kernel
theorem glue_len : ∀ i, (edge i*heel (target i).1 true (target i).2*(edge i).adj*heel (origin i).1 true (origin i).2).trace = ⟨-436,-1216,-536⟩ := by decide +kernel
theorem glued_trace : ∀ i, (edge i*heel (target i).1 true (target i).2*(edge i).adj).trace = ⟨0,0,0⟩ := by decide +kernel
theorem glue_det : ∀ i, (heel (origin i).1 true (origin i).2*(edge i*heel (target i).1 true (target i).2*(edge i).adj)*
    normal (origin i).1 true (origin i).2).trace = ⟨-1400,-3892,-1708⟩ := by decide +kernel

theorem cuff_moves (v b j) : ad (cuff v b j).mat (nr v b j) = nr v b j := by rw [nr,ad_smul,v3_ad,turn_table]

theorem cuff_foot (v b j) : ∃ d, (d = 2*hl ∨ d = -(2*hl)) ∧ ad (cuff v b j).mat (ft v b j) = lay v b j (boost d Lifted.base) := by
  have k' := Kf_pos.ne'
  have dt := (cuff_mem v b j).1
  set g := ad (cuff v b j).mat (ft v b j) with hg
  have ge : g = Kf⁻¹ • (cuff v b j*heel v b j*(cuff v b j).adj).v3 := by rw [hg,ft,ad_smul,v3_ad]
  have a : lor g (ft v b j) = Real.cosh (2*hl) := by
    rw [ge,ft,lor_smul,v3_two (turned_trace v b j) (heel_trace v b j) (turn_len v b j)]
    have : -(⟨-9876,-27672,-12304⟩ : Int3).real/2 = Kf^2*Real.cosh (2*hl) := by
      have c2 : Real.cosh (2*hl) = 2*C^2-1 := by rw [Real.cosh_two_mul]; unfold C; linarith [Real.cosh_sq_sub_sinh_sq hl]
      rw [Kf_sq,c2,hC]; simp only [Int3.real]; push_cast
      linear_combination -(2*Hurwitz.eta^7+28*Hurwitz.eta^6+174*Hurwitz.eta^5+640*Hurwitz.eta^4+1570*Hurwitz.eta^3+2782*Hurwitz.eta^2+3912*Hurwitz.eta+4938)*Int3.root
    rw [this]; field_simp; ring
  have n : lor g (nr v b j) = 0 := by
    conv_lhs => rw [←cuff_moves v b j]
    rw [hg,ad_lor dt,ft_nr]
  have u : lor g g = 1 := by rw [hg,ad_lor dt,ft_unit]
  have co := frame_coords (lay_lorentz v b j) g
  rw [lay_base,lay_e2,a,n,neg_zero] at co
  set y := det3 (ft v b j) g (nr v b j)
  rw [co,(lay_lorentz v b j).inner] at u
  simp only [lor,Klein.Primitive.Lifted.dot] at u
  have : (y-Real.sinh (2*hl))*(y+Real.sinh (2*hl)) = 0 := by linear_combination -u+Real.cosh_sq_sub_sinh_sq (2*hl)
  rcases mul_eq_zero.mp this with h|h
  · refine ⟨2*hl,.inl rfl,?_⟩
    rw [co,sub_eq_zero.mp h]; congr 1; simp [boost,Klein.Primitive.Lifted.base]
  · refine ⟨-(2*hl),.inr rfl,?_⟩
    rw [co,eq_neg_of_add_eq_zero_left h]; congr 1; simp [boost,Klein.Primitive.Lifted.base]

theorem shift_boost {L : Lin} (hL : Lorentz L) (d : ℝ) (q : UnitVector) :
    act hL (flipX (shiftEast d q)) = act ((boostLin_lorentz (-d)).trans hL) (flipX q) := by
  apply coord3_inj
  change L _ = L _
  congr 1
  change (Real.cosh d*q.time+Real.sinh d*q.x,-(Real.sinh d*q.time+Real.cosh d*q.x),q.y) =
    (Real.cosh (-d)*q.time+Real.sinh (-d)*(-q.x),Real.sinh (-d)*q.time+Real.cosh (-d)*(-q.x),q.y)
  rw [Real.cosh_neg,Real.sinh_neg]
  ext <;> simp only <;> ring

theorem boost_e2 (d : ℝ) : boost d e2 = e2 := by simp [boost,e2]

theorem turn_ok (v b j) (q : UnitVector) : proj quartic (pose v b j (shiftEast (2*hl) q)) = proj quartic (pose v b j q) := by
  obtain ⟨d,hd,e⟩ := cuff_foot v b j
  have t (q : UnitVector) : proj quartic (act (lay_lorentz v b j) q) = proj quartic (act ((boostLin_lorentz d).trans (lay_lorentz v b j)) q) := by
    refine carried (cuff_mem v b j) (lay_lorentz _ _ _) _ ?_ ?_ q
    · rw [lay_base,e]; rfl
    · rw [lay_e2,cuff_moves]; change _ = lay v b j (boost d e2); rw [boost_e2,lay_e2]
  have back : shiftEast (-(2*hl)) (shiftEast (2*hl) q) = q := by
    have := Fit.east_add (-(2*hl)) (2*hl) q
    rw [this,neg_add_cancel]; apply Klein.Hexagonal.equal_xy <;> simp [shiftEast,Klein.Hexagonal.UnitVector.east]
  rcases hd with rfl|rfl
  · have := t (flipX (shiftEast (2*hl) q))
    refine this.trans ?_
    have s := shift_boost (lay_lorentz v b j) (-(2*hl)) (shiftEast (2*hl) q)
    rw [back] at s; simp only [neg_neg] at s
    exact congrArg _ s.symm
  · have := t (flipX q)
    refine Eq.trans ?_ this.symm
    exact congrArg _ (shift_boost (lay_lorentz v b j) (2*hl) q)

theorem glue_ok (i : Fin 6) (q : UnitVector) : proj quartic (pose (target i).1 true (target i).2 q) =
    proj quartic (pose (origin i).1 true (origin i).2 (shiftEast scale (collarTurn false q))) := by
  have k := S_pos.ne'
  have k' := Kf_pos.ne'
  have e : pose (origin i).1 true (origin i).2 (shiftEast scale (collarTurn false q)) =
      act ((flip_lorentz.trans (boostLin_lorentz (-scale))).trans (lay_lorentz (origin i).1 true (origin i).2)) (flipX q) := by
    refine (shift_boost (lay_lorentz (origin i).1 true (origin i).2) scale (collarTurn false q)).trans ?_
    apply coord3_inj
    change lay _ _ _ (boost (-scale) _) = lay _ _ _ (boost (-scale) _)
    congr 2
  rw [e]
  refine carried (edge_mem i) (lay_lorentz _ _ _) _ ?_ ?_ (flipX q)
  · rw [lay_base]
    change _ = lay (origin i).1 true (origin i).2 (boost (-scale) (flipLin Lifted.base))
    set g := ad (edge i).mat (ft (target i).1 true (target i).2) with hg
    have ge : g = Kf⁻¹ • (edge i*heel (target i).1 true (target i).2*(edge i).adj).v3 := by rw [hg,ft,ad_smul,v3_ad]
    have a : lor g (ft (origin i).1 true (origin i).2) = Real.cosh scale := by
      rw [ge,ft,lor_smul,v3_two (glued_trace i) (heel_trace _ _ _) (glue_len i)]
      have : -(⟨-436,-1216,-536⟩ : Int3).real/2 = Kf^2*Real.cosh scale := by
        rw [Kf_sq,cosh_scale,hC]; simp only [Int3.real]; push_cast
        linear_combination -(2*Hurwitz.eta^4+18*Hurwitz.eta^3+68*Hurwitz.eta^2+148*Hurwitz.eta+218)*Int3.root
      rw [this]; field_simp; ring
    have n : lor g (nr (origin i).1 true (origin i).2) = 0 := by
      have m : nr (origin i).1 true (origin i).2 = (-1:ℝ) • ad (edge i).mat (nr (target i).1 true (target i).2) := by
        rw [nr,nr,ad_smul,v3_ad,glue_table]
        have : (Quat.scale ⟨-1,0,0⟩ (normal (origin i).1 true (origin i).2)).v3 = (-1:ℝ) • (normal (origin i).1 true (origin i).2).v3 := by
          rw [v3,mat_scale,vec_smul]; congr 1; simp [Int3.real]
        rw [this,smul_smul,smul_smul]; congr 1; ring
      rw [m,hg,show ad (edge i).mat (ft (target i).1 true (target i).2) = (1:ℝ) • ad (edge i).mat (ft (target i).1 true (target i).2) by rw [one_smul],
        lor_smul,ad_lor (edge_mem i).1,ft_nr,mul_zero]
    have y : det3 (ft (origin i).1 true (origin i).2) g (nr (origin i).1 true (origin i).2) = -Real.sinh scale := by
      rw [ge,ft,nr,det3_smul,v3_three (heel_trace _ _ _) (glued_trace i) (normal_trace _ _ _) (glue_det i)]
      have : -(⟨-1400,-3892,-1708⟩ : Int3).real/2 = 2*S*Kf^2*Real.sinh scale := by
        have : 2*S*Kf^2*Real.sinh scale = 32*(C^2-1)*(2*C-1)*(4*Real.cosh scale*(2*Real.cosh scale^2-1)*(Real.cosh scale^2-1)) := by
          rw [Kf_sq]; linear_combination 32*(C^2-1)*(2*C-1)*S_scale
        rw [this,cosh_scale,hC]; simp only [Int3.real]; push_cast
        linear_combination -(2*Hurwitz.eta^8+26*Hurwitz.eta^7+140*Hurwitz.eta^6+404*Hurwitz.eta^5+672*Hurwitz.eta^4+650*Hurwitz.eta^3+432*Hurwitz.eta^2+474*Hurwitz.eta+700)*Int3.root
      rw [this]; field_simp; ring
    rw [frame_coords (lay_lorentz (origin i).1 true (origin i).2) g,lay_base,lay_e2,a,n,y]
    congr 1; simp [boost,flip_apply,mirrorPoint,Klein.Primitive.Lifted.base]
  · rw [lay_e2]
    change _ = lay (origin i).1 true (origin i).2 (boost (-scale) (flipLin e2))
    have : boost (-scale) (flipLin e2) = -e2 := by rw [flip_apply]; simp [boost,mirrorPoint,e2]
    rw [this,map_neg,lay_e2,nr,nr,ad_smul,v3_ad,glue_table]
    have : (Quat.scale ⟨-1,0,0⟩ (normal (origin i).1 true (origin i).2)).v3 = -(normal (origin i).1 true (origin i).2).v3 := by
      rw [v3,mat_scale,vec_smul,show (⟨-1,0,0⟩ : Int3).real = -1 by simp [Int3.real],neg_one_smul]; rfl
    rw [this,smul_neg]

/-- The glued model of the reference marking lies over the quotient by the group of the quartic. -/
def fit : Fit reference (proj quartic) where
  pose := pose
  same v b j k q := coord3_inj (normals_span v b fun i => by
    have := (placed v b j q i).trans (placed v b k q i).symm
    linarith)
  side := side_ok
  turn v b j q := by rw [width_ref]; exact turn_ok v b j q
  glue i q := by rw [shift_ref]; exact glue_ok i q

#print axioms fit
end
end Klein.Order
