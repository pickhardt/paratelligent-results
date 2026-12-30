import NPose

/-! # The quartic is the glued model: the frames fit
The normalized frames along the 24 cuffs satisfy the three conditions of a `Fit` for the
reference marking (all cuffs of length `8s`, all twists `s`) and the group of the quartic. -/
namespace Klein.Order
open Stability.Tiles.Triangulation
open Hurwitz (eta)
open Klein.Primitive Klein.Primitive.Lifted Klein.Fuchs
open Klein.Primitive.Lifted.Darts.Project (det3)
open Klein.Hexagonal (scale scale_pos crossing coord3 act UnitVector reference support width shift edgeAt orientX flipX shiftEast collarTurn)
open Quat hiding scale
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

/-- The half-length of a cuff. -/
def hl : ℝ := 4*scale
def C : ℝ := Real.cosh hl
def S : ℝ := Real.sinh hl
/-- The distance between adjacent cuffs of a hexagon. -/
def gapd : ℝ := crossing hl hl hl
def cd : ℝ := Real.cosh gapd
def sd : ℝ := Real.sinh gapd

theorem hl_pos : 0 < hl := mul_pos (by norm_num) scale_pos
theorem S_pos : 0 < S := Real.sinh_pos_iff.mpr hl_pos
theorem sd_pos : 0 < sd := Real.sinh_pos_iff.mpr (Klein.Hexagonal.crossing_pos hl_pos hl_pos _)
theorem hS : S^2 = C^2-1 := by have := Real.cosh_sq_sub_sinh_sq hl; unfold S C; linarith
theorem hsd : sd^2 = cd^2-1 := by have := Real.cosh_sq_sub_sinh_sq gapd; unfold sd cd; linarith
theorem cosh_scale : Real.cosh scale = (1+eta)/2 := by
  rw [Klein.Hexagonal.polygon,Standard.eta_cos]; ring
theorem hC : C = (2+3*eta+eta^2)/2 := by
  have two (t : ℝ) : Real.cosh (2*t) = 2*Real.cosh t^2-1 := by rw [Real.cosh_two_mul]; linarith [Real.cosh_sq_sub_sinh_sq t]
  unfold C hl
  rw [show 4*scale = 2*(2*scale) by ring,two,two,cosh_scale]
  linear_combination (eta/2+3/2)*Int3.root
theorem C_big : 1 < C := Real.one_lt_cosh.mpr hl_pos.ne'
theorem hcd : cd*(C-1) = C := by
  have e : cd*(S*S) = C*C+C := Klein.Hexagonal.seam_equation hl_pos hl_pos hl
  have : (C+1)*(cd*(C-1)-C) = 0 := by linear_combination e-cd*hS
  rcases mul_eq_zero.mp this with h|h
  · linarith [C_big]
  · linarith
theorem hsd2 : sd^2*(C-1)^2 = 2*C-1 := by linear_combination (C-1)^2*hsd+(cd*(C-1)+C)*hcd
/-- The hyperbolic sine of the half-length and that of the twist. -/
theorem S_scale : S*Real.sinh scale = 4*Real.cosh scale*(2*Real.cosh scale^2-1)*(Real.cosh scale^2-1) := by
  have q := Real.cosh_sq_sub_sinh_sq scale
  have e : S = 4*Real.sinh scale*Real.cosh scale*(2*Real.cosh scale^2-1) := by
    unfold S hl
    rw [show 4*scale = 2*(2*scale) by ring,Real.sinh_two_mul,Real.sinh_two_mul,Real.cosh_two_mul]
    linear_combination -(4*Real.sinh scale*Real.cosh scale)*q
  rw [e]; linear_combination -(4*Real.cosh scale*(2*Real.cosh scale^2-1))*q

/-- The size of the listed feet. -/
def Kf : ℝ := 4*S*(C-1)*sd
theorem Kf_pos : 0 < Kf := mul_pos (mul_pos (mul_pos (by norm_num) S_pos) (sub_pos.mpr C_big)) sd_pos
theorem Kf_sq : Kf^2 = 16*(C^2-1)*(2*C-1) := by unfold Kf; linear_combination 16*(C-1)^2*sd^2*hS+16*(C^2-1)*hsd2

def ft (v : Fin 4) (b : Bool) (j : Fin 3) : Space := Kf⁻¹ • (heel v b j).v3
def nr (v : Fin 4) (b : Bool) (j : Fin 3) : Space := (-(2*S)⁻¹) • (normal v b j).v3

theorem lor_smul (r s : ℝ) (p q : Space) : lor (r • p) (s • q) = r*s*lor p q := by
  simp only [lor,Klein.Primitive.Lifted.dot,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring
theorem det3_smul (r s t : ℝ) (p q u : Space) : det3 (r • p) (s • q) (t • u) = r*s*t*det3 p q u := by
  simp only [det3,Klein.Primitive.Lifted.det,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; ring

theorem ft_unit (v b j) : lor (ft v b j) (ft v b j) = 1 := by
  have k := Kf_pos.ne'
  rw [ft,lor_smul,v3_two (heel_trace v b j) (heel_trace v b j) (table_ff v b j)]
  have : -(⟨-384,-1072,-488⟩ : Int3).real/2 = Kf^2 := by
    rw [Kf_sq,hC]; simp only [Int3.real]; push_cast
    linear_combination -(4*eta^3+32*eta^2+104*eta+192)*Int3.root
  rw [this]; field_simp; ring
theorem nr_unit (v b j) : lor (nr v b j) (nr v b j) = -1 := by
  have k := S_pos.ne'
  rw [nr,lor_smul,v3_two (normal_trace v b j) (normal_trace v b j) (table_nn v b j)]
  have : -(⟨10,46,20⟩ : Int3).real/2 = -(4*S^2) := by
    rw [hS,hC]; simp only [Int3.real]; push_cast
    linear_combination (eta+5)*Int3.root
  rw [this]; field_simp; ring
theorem nr_next (v b j) : lor (nr v b (j+1)) (nr v b j) = cd ∧ lor (nr v b (j+2)) (nr v b j) = cd := by
  have k := S_pos.ne'
  have : -(⟨-26,-58,-24⟩ : Int3).real/2 = 4*S^2*cd := by
    have : 4*S^2*cd = 4*C*(C+1) := by linear_combination 4*cd*hS+4*(C+1)*hcd
    rw [this,hC]; simp only [Int3.real]; push_cast
    linear_combination -(eta+5)*Int3.root
  constructor
  · rw [nr,nr,lor_smul,v3_two (normal_trace _ _ _) (normal_trace _ _ _) (table_nm v b j).1,this]; field_simp; ring
  · rw [nr,nr,lor_smul,v3_two (normal_trace _ _ _) (normal_trace _ _ _) (table_nm v b j).2,this]; field_simp; ring
theorem ft_nr (v b j) : lor (ft v b j) (nr v b j) = 0 := by
  rw [ft,nr,lor_smul,v3_two (heel_trace _ _ _) (normal_trace _ _ _) (table_fn v b j).1]; simp [Int3.real]
theorem nr_ft (v b j) : lor (nr v b (j+1)) (ft v b j) = -(sd*C) ∧ lor (nr v b (j+2)) (ft v b j) = -sd := by
  have k := S_pos.ne'
  have k' := Kf_pos.ne'
  have e : S^2*(C-1)*sd^2 = (C+1)*(2*C-1) := by linear_combination (C-1)*sd^2*hS+(C+1)*hsd2
  constructor
  · rw [ft,nr,lor_smul,v3_two (normal_trace _ _ _) (heel_trace _ _ _) (table_fn v b j).2.1]
    have : -(⟨-264,-744,-332⟩ : Int3).real/2 = 2*S*Kf*(sd*C) := by
      have : 2*S*Kf*(sd*C) = 8*(C+1)*C*(2*C-1) := by unfold Kf; linear_combination 8*C*e
      rw [this,hC]; simp only [Int3.real]; push_cast
      linear_combination -(2*eta^3+16*eta^2+56*eta+116)*Int3.root
    rw [this]; field_simp; ring
  · rw [ft,nr,lor_smul,v3_two (normal_trace _ _ _) (heel_trace _ _ _) (table_fn v b j).2.2]
    have : -(⟨-72,-208,-88⟩ : Int3).real/2 = 2*S*Kf*sd := by
      have : 2*S*Kf*sd = 8*(C+1)*(2*C-1) := by unfold Kf; linear_combination 8*e
      rw [this,hC]; simp only [Int3.real]; push_cast
      linear_combination -(4*eta+20)*Int3.root
    rw [this]; field_simp; ring
def sg (b : Bool) : ℝ := if b then 1 else -1
theorem det_nr (v b j) : det3 (ft v b j) (nr v b (j+1)) (nr v b j) = sg b*(sd*S) ∧ det3 (ft v b j) (nr v b (j+2)) (nr v b j) = 0 := by
  have k := S_pos.ne'
  have k' := Kf_pos.ne'
  constructor
  · rw [ft,nr,nr,det3_smul,v3_three (heel_trace _ _ _) (normal_trace _ _ _) (normal_trace _ _ _) (table_det v b j).1]
    have : -(⟨-1792,-5012,-2240⟩ : Int3).real/2 = 4*S^2*Kf*(sd*S) := by
      have : 4*S^2*Kf*(sd*S) = 16*(C^2-1)*(C+1)*(2*C-1) := by
        unfold Kf; linear_combination 16*(S^2*(C-1)*sd^2+(C^2-1)*(C-1)*sd^2)*hS+16*(C^2-1)*(C+1)*hsd2
      rw [this,hC]; simp only [Int3.real]; push_cast
      linear_combination -(2*eta^5+22*eta^4+108*eta^3+316*eta^2+618*eta+896)*Int3.root
    have m : (⟨1792,5012,2240⟩ : Int3).real = -(⟨-1792,-5012,-2240⟩ : Int3).real := by simp only [Int3.real]; push_cast; ring
    cases b
    · simp only [Bool.false_eq_true,if_false,m,sg]
      rw [neg_div,this]; field_simp; ring
    · simp only [if_true,sg]
      rw [this]; field_simp; ring
  · rw [ft,nr,nr,det3_smul,v3_three (heel_trace _ _ _) (normal_trace _ _ _) (normal_trace _ _ _) (table_det v b j).2]; simp [Int3.real]
theorem ft_upper (v b j) : upper (ft v b j) := ⟨ft_unit v b j,by
  have := Int3.pos (table_time v b j)
  change 0 < Kf⁻¹*(heel v b j).v3.1
  rw [v3_time]; exact mul_pos (inv_pos.mpr Kf_pos) (by linarith)⟩

/-! ### The frames -/

def lay (v : Fin 4) (b : Bool) (j : Fin 3) : Lin := (frame_exists (ft_upper v b j) (nr_unit v b j) (ft_nr v b j)).choose
theorem lay_lorentz (v b j) : Lorentz (lay v b j) := (frame_exists (ft_upper v b j) (nr_unit v b j) (ft_nr v b j)).choose_spec.1
theorem lay_base (v b j) : lay v b j Lifted.base = ft v b j := (frame_exists (ft_upper v b j) (nr_unit v b j) (ft_nr v b j)).choose_spec.2.1
theorem lay_e2 (v b j) : lay v b j e2 = nr v b j := (frame_exists (ft_upper v b j) (nr_unit v b j) (ft_nr v b j)).choose_spec.2.2

/-- The placement along a cuff. The glued model and the hyperboloid have opposite orientations. -/
def pose (v : Fin 4) (b : Bool) (j : Fin 3) : UnitVector ≃ᵢ UnitVector := flipX.trans (act (lay_lorentz v b j))
theorem pose_coord (v b j) (q : UnitVector) : coord3 (pose v b j q) = lay v b j (q.time,-q.x,q.y) := rfl

theorem nr_coords (v b j) : nr v b (j+1) = lay v b j (-(sd*C),sg b*(sd*S),-cd) ∧ nr v b (j+2) = lay v b j (-sd,0,-cd) ∧
    nr v b j = lay v b j (0,0,1) := by
  have h := lay_lorentz v b j
  refine ⟨?_,?_,(lay_e2 v b j).symm⟩
  · rw [frame_coords h (nr v b (j+1)),lay_base,lay_e2,(nr_ft v b j).1,(det_nr v b j).1,(nr_next v b j).1]
  · rw [frame_coords h (nr v b (j+2)),lay_base,lay_e2,(nr_ft v b j).2,(det_nr v b j).2,(nr_next v b j).2]

/-- The sides of the regular hexagon in the coordinates along a cuff. -/
theorem hexagon_sides (j : Fin 3) (q : UnitVector) :
    let U := support hl hl hl
    S*U (2*((j+2 : Fin 3).val : Fin 6)) q = sd*(U (2*(j.val : Fin 6)+1) q+C*U (2*(j.val : Fin 6)-1) q)-cd*S*U (2*(j.val : Fin 6)) q ∧
    S*U (2*((j+1 : Fin 3).val : Fin 6)) q = sd*(C*U (2*(j.val : Fin 6)+1) q+U (2*(j.val : Fin 6)-1) q)-cd*S*U (2*(j.val : Fin 6)) q := by
  have h1 := hS
  have h2 := hsd
  have h3 := hcd
  have h4 : cd*S^2 = C^2+C := by linear_combination cd*hS+(C+1)*hcd
  have u : ∀ i, support hl hl hl i q = ![q.x,q.y,sd*q.time-cd*q.x,S*(cd*q.time-sd*q.x)-C*q.y,sd*(C*q.time-S*q.y)-cd*q.x,S*q.time-C*q.y] i := by
    intro i; fin_cases i <;> rfl
  intro U
  change S*support hl hl hl _ q = sd*(support hl hl hl _ q+C*support hl hl hl _ q)-cd*S*support hl hl hl _ q ∧
    S*support hl hl hl _ q = sd*(C*support hl hl hl _ q+support hl hl hl _ q)-cd*S*support hl hl hl _ q
  simp only [u]
  fin_cases j
  · constructor
    · change S*(sd*(C*q.time-S*q.y)-cd*q.x) = sd*(q.y+C*(S*q.time-C*q.y))-cd*S*q.x
      linear_combination -sd*q.y*h1
    · change S*(sd*q.time-cd*q.x) = sd*(C*q.y+(S*q.time-C*q.y))-cd*S*q.x
      ring
  · constructor
    · change S*q.x = sd*((S*(cd*q.time-sd*q.x)-C*q.y)+C*q.y)-cd*S*(sd*q.time-cd*q.x)
      linear_combination S*q.x*h2
    · change S*(sd*(C*q.time-S*q.y)-cd*q.x) = sd*(C*(S*(cd*q.time-sd*q.x)-C*q.y)+q.y)-cd*S*(sd*q.time-cd*q.x)
      linear_combination -sd*q.y*h1+C*S*q.x*h2+(-S*sd*q.time+S*(cd+1)*q.x)*h3+0*h4
  · constructor
    · change S*(sd*q.time-cd*q.x) = sd*((S*q.time-C*q.y)+C*(S*(cd*q.time-sd*q.x)-C*q.y))-cd*S*(sd*(C*q.time-S*q.y)-cd*q.x)
      linear_combination C*S*q.x*h2-sd*q.y*h4+S*(cd+1)*q.x*h3
    · change S*q.x = sd*(C*(S*q.time-C*q.y)+(S*(cd*q.time-sd*q.x)-C*q.y))-cd*S*(sd*(C*q.time-S*q.y)-cd*q.x)
      linear_combination S*q.x*h2-sd*q.y*h4+S*sd*q.time*h3

theorem width_ref (i : Fin 6) : width reference i = hl := by
  change reference.val _ = _
  rw [Klein.Hexagonal.coords,if_pos (by revert i; decide)]; rfl
theorem shift_ref (i : Fin 6) : shift reference i = scale := by
  change reference.val _ = _
  rw [Klein.Hexagonal.coords,if_neg (by revert i; decide)]

#print axioms hexagon_sides
#print axioms nr_coords
end
end Klein.Order
