import NAdjoint

/-! # The cuffs of the glued model in the hyperbolic plane
Each of the 24 elements of the principal congruence group listed in the table of the hexagons
has an axis, a unit normal, and a foot: the end of the common perpendicular with the axis of the
cuff before it. They give a coordinate frame along each cuff. Exact computations in the
order show that these frames fit together as the glued model of the reference marking prescribes. -/
namespace Klein.Order
open Stability.Tiles.Triangulation
open Hurwitz (eta t)
open Klein.Primitive.Lifted Klein.Fuchs
open Klein.Primitive.Lifted.Darts.Project (det3)
open Klein.Hexagonal (scale scale_pos crossing coord3 act)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

/-! ### A frame from a point and a normal -/

def e2 : Space := (0,0,1)

theorem frame_exists {f n : Space} (hf : upper f) (hn : lor n n = -1) (h : lor f n = 0) :
    ∃ L : Lin, Lorentz L ∧ L Primitive.Lifted.base = f ∧ L e2 = n := by
  let c := carryEquiv hf
  have hc : Lorentz c := carry_lorentz hf
  let m := c.symm n
  have cb : c Primitive.Lifted.base = f := carry_base
  have m1 : m.1 = 0 := by
    have := hc.symm.inner f n
    rw [h,←cb,ContinuousLinearEquiv.symm_apply_apply] at this
    simpa [lor,Primitive.Lifted.dot,Primitive.Lifted.base] using this
  have mm : m.2.1^2+m.2.2^2 = 1 := by
    have := hc.symm.inner n n
    rw [hn] at this
    change lor m m = _ at this
    simp only [lor,Primitive.Lifted.dot,m1] at this; linarith
  let R : Lin := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (p.1,m.2.2*p.2.1+m.2.1*p.2.2,-m.2.1*p.2.1+m.2.2*p.2.2)
      invFun := fun p => (p.1,m.2.2*p.2.1-m.2.1*p.2.2,m.2.1*p.2.1+m.2.2*p.2.2)
      map_add' := fun p q => by ext <;> simp <;> ring
      map_smul' := fun r p => by ext <;> simp <;> ring
      left_inv := fun p => by
        ext
        · rfl
        · simp only; linear_combination p.2.1*mm
        · simp only; linear_combination p.2.2*mm
      right_inv := fun p => by
        ext
        · rfl
        · simp only; linear_combination p.2.1*mm
        · simp only; linear_combination p.2.2*mm }
  have ra (p : Space) : R p = (p.1,m.2.2*p.2.1+m.2.1*p.2.2,-m.2.1*p.2.1+m.2.2*p.2.2) := rfl
  have inner (p q : Space) : lor (R p) (R q) = lor p q := by
    rw [ra,ra]; simp only [lor,Primitive.Lifted.dot]; linear_combination -(p.2.1*q.2.1+p.2.2*q.2.2)*mm
  have hR : Lorentz R := ⟨fun p => by unfold upper; rw [inner,ra],inner,fun p q s => by
    rw [ra,ra,ra]; simp only [det3,Primitive.Lifted.det]
    linear_combination (p.1*(q.2.1*s.2.2-q.2.2*s.2.1)-q.1*(p.2.1*s.2.2-p.2.2*s.2.1)+s.1*(p.2.1*q.2.2-p.2.2*q.2.1))*mm⟩
  refine ⟨R.trans c,hR.trans hc,?_,?_⟩
  · change c (R Primitive.Lifted.base) = f
    rw [ra]; simp only [Primitive.Lifted.base,mul_zero,add_zero]; exact cb
  · change c (R e2) = n
    have : R e2 = m := by rw [ra]; ext <;> simp [e2,m1]
    rw [this]; exact c.apply_symm_apply n

/-- The coordinates of a vector in a frame. -/
theorem frame_coords {L : Lin} (h : Lorentz L) (g : Space) :
    g = L (lor g (L Primitive.Lifted.base),det3 (L Primitive.Lifted.base) g (L e2),-lor g (L e2)) := by
  obtain ⟨u,rfl⟩ := L.surjective g
  rw [h.inner,h.inner,h.volume]
  congr 1
  ext <;> simp [lor,Primitive.Lifted.dot,Primitive.Lifted.base,e2,det3,Primitive.Lifted.det]

theorem frame_unique {L M : Lin} (h : Lorentz L) (k : Lorentz M) (a : L Primitive.Lifted.base = M Primitive.Lifted.base) (b : L e2 = M e2) (p : Space) :
    L p = M p := by
  rw [frame_coords k (L p),←a,←b,h.inner,h.inner,h.volume]
  congr 1
  ext <;> simp [lor,Primitive.Lifted.dot,Primitive.Lifted.base,e2,det3,Primitive.Lifted.det]

/-! ### Traces are Lorentz products -/

theorem pure_two (p q : Space) : (pure3 p*pure3 q).trace = -2*lor p q := by
  simp [pure3,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,lor,Primitive.Lifted.dot]; ring
theorem pure_three (p q r : Space) : (pure3 p*pure3 q*pure3 r).trace = -2*det3 p q r := by
  simp [pure3,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,det3,Primitive.Lifted.det]; ring

namespace Quat
theorem mat_trace (p : Quat) : p.mat.trace = p.trace.real := by
  obtain ⟨a,b,c,d⟩ := p
  change (RealQuaternion.mat (a.real,b.real,c.real,d.real)).trace = _
  simp only [RealQuaternion.mat,Matrix.trace_fin_two_of,trace,Int3.real_add,Int3.real_neg,Int3.real_mul,real_T]; ring
def adj (p : Quat) : Quat := ⟨p.a+p.c+ -(T*p.d),-p.b,-p.c,-p.d⟩
theorem adj_mat (p : Quat) : p.adj.mat = p.mat.adjugate := by
  refine Eq.trans ?_ (mat_adj _ _ _ _).symm
  simp only [mat,real,adj,Int3.real_add,Int3.real_neg,Int3.real_mul,real_T]
/-- The vector of a quaternion. -/
def v3 (p : Quat) : Space := vec p.mat
theorem v3_two {p q : Quat} {r : Int3} (hp : p.trace = ⟨0,0,0⟩) (hq : q.trace = ⟨0,0,0⟩) (h : (p*q).trace = r) :
    lor p.v3 q.v3 = -r.real/2 := by
  have z : (⟨0,0,0⟩ : Int3).real = 0 := by simp [Int3.real]
  have := pure_two p.v3 q.v3
  rw [v3,v3,pure_vec _ (by rw [mat_trace,hp,z]),pure_vec _ (by rw [mat_trace,hq,z]),←mat_mul,mat_trace,h] at this
  rw [v3,v3]; linarith
theorem v3_three {p q s : Quat} {r : Int3} (hp : p.trace = ⟨0,0,0⟩) (hq : q.trace = ⟨0,0,0⟩) (hs : s.trace = ⟨0,0,0⟩) (h : (p*q*s).trace = r) :
    det3 p.v3 q.v3 s.v3 = -r.real/2 := by
  have z : (⟨0,0,0⟩ : Int3).real = 0 := by simp [Int3.real]
  have := pure_three p.v3 q.v3 s.v3
  rw [v3,v3,v3,pure_vec _ (by rw [mat_trace,hp,z]),pure_vec _ (by rw [mat_trace,hq,z]),pure_vec _ (by rw [mat_trace,hs,z]),
    ←mat_mul,←mat_mul,mat_trace,h] at this
  rw [v3,v3,v3]; linarith
/-- Conjugation in the order is the action of the group. -/
theorem v3_ad (m p : Quat) : ad m.mat p.v3 = (m*p*m.adj).v3 := by
  rw [v3,ad_vec,v3,mat_mul,mat_mul,adj_mat]
def time2 (p : Quat) : Int3 := ⟨2,0,0⟩*p.b+T*p.c+p.d
theorem v3_time (p : Quat) : p.v3.1 = p.time2.real/2 := by
  obtain ⟨a,b,c,d⟩ := p
  change ((RealQuaternion.mat (a.real,b.real,c.real,d.real)) 0 1-(RealQuaternion.mat (a.real,b.real,c.real,d.real)) 1 0)/2 = _
  simp only [RealQuaternion.mat,time2,Int3.real_add,Int3.real_mul,real_T]
  simp [Int3.real]
end Quat
open Quat

/-! ### Signs in `ℤ[η]` -/

theorem eta_bounds : (12469796:ℝ)/10^7 < eta ∧ eta < 12469797/10^7 := by
  have r := Int3.root
  have p := Hurwitz.eta_spec.2
  constructor
  · by_contra h
    have h := not_lt.mp h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr p.le),mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr p.le)) (by linarith : 0 ≤ eta)]
  · by_contra h
    have h := not_lt.mp h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr p.le),mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr p.le)) (by linarith : 0 ≤ eta)]

/-- A lower bound for `10¹⁴(x+yη+zη²)`. -/
def Int3.low (a : Int3) : ℤ := a.x*10^14+min (a.y*12469796*10^7) (a.y*12469797*10^7)+min (a.z*12469796^2) (a.z*12469797^2)
theorem Int3.pos {a : Int3} (h : 0 < a.low) : 0 < a.real := by
  obtain ⟨l,u⟩ := eta_bounds
  have h' : (0:ℝ) < a.low := by exact_mod_cast h
  have y : ((min (a.y*12469796*10^7) (a.y*12469797*10^7) : ℤ) : ℝ) ≤ 10^14*(a.y*eta) := by
    rcases le_total 0 a.y with s|s
    · have s' : (0:ℝ) ≤ a.y := by exact_mod_cast s
      refine le_trans (Int.cast_le.mpr (min_le_left _ _)) ?_
      push_cast; nlinarith
    · have s' : (a.y:ℝ) ≤ 0 := by exact_mod_cast s
      refine le_trans (Int.cast_le.mpr (min_le_right _ _)) ?_
      push_cast; nlinarith
  have l2 : (12469796:ℝ)^2/10^14 ≤ eta^2 := by nlinarith
  have u2 : eta^2 ≤ (12469797:ℝ)^2/10^14 := by nlinarith
  have z : ((min (a.z*12469796^2) (a.z*12469797^2) : ℤ) : ℝ) ≤ 10^14*(a.z*eta^2) := by
    rcases le_total 0 a.z with s|s
    · have s' : (0:ℝ) ≤ a.z := by exact_mod_cast s
      refine le_trans (Int.cast_le.mpr (min_le_left _ _)) ?_
      push_cast; nlinarith
    · have s' : (a.z:ℝ) ≤ 0 := by exact_mod_cast s
      refine le_trans (Int.cast_le.mpr (min_le_right _ _)) ?_
      push_cast; nlinarith
  unfold Int3.low at h'
  push_cast at h' y z
  unfold Int3.real
  nlinarith

/-! ### The axes and feet of the 24 cuffs -/

def normal (v : Fin 4) (b : Bool) (j : Fin 3) : Quat := axis (cuff v b j)
def heel (v : Fin 4) (b : Bool) (j : Fin 3) : Quat :=
  Quat.scale ⟨0,3,1⟩ (normal v b (j+2))+Quat.scale ⟨2,3,1⟩ (normal v b j)

theorem normal_trace : ∀ v b j, (normal v b j).trace = ⟨0,0,0⟩ := by decide +kernel
theorem heel_trace : ∀ v b j, (heel v b j).trace = ⟨0,0,0⟩ := by decide +kernel
theorem table_nn : ∀ v b j, (normal v b j*normal v b j).trace = ⟨10,46,20⟩ := by decide +kernel
theorem table_nm : ∀ v b j, (normal v b (j+1)*normal v b j).trace = ⟨-26,-58,-24⟩ ∧ (normal v b (j+2)*normal v b j).trace = ⟨-26,-58,-24⟩ := by decide +kernel
theorem table_ff : ∀ v b j, (heel v b j*heel v b j).trace = ⟨-384,-1072,-488⟩ := by decide +kernel
theorem table_fn : ∀ v b j, (heel v b j*normal v b j).trace = ⟨0,0,0⟩ ∧ (normal v b (j+1)*heel v b j).trace = ⟨-264,-744,-332⟩ ∧
    (normal v b (j+2)*heel v b j).trace = ⟨-72,-208,-88⟩ := by decide +kernel
theorem table_det : ∀ v b j, (heel v b j*normal v b (j+1)*normal v b j).trace = (if b then ⟨-1792,-5012,-2240⟩ else ⟨1792,5012,2240⟩) ∧
    (heel v b j*normal v b (j+2)*normal v b j).trace = ⟨0,0,0⟩ := by decide +kernel
theorem table_time : ∀ v b j, 0 < (heel v b j).time2.low := by decide +kernel

theorem side_table : ∀ v j, seam v (j+2)*normal v true j*(seam v (j+2)).adj = normal v false j ∧
    seam v (j+2)*heel v true j*(seam v (j+2)).adj = heel v false j := by decide +kernel
theorem turn_table : ∀ v b j, cuff v b j*normal v b j*(cuff v b j).adj = normal v b j := by decide +kernel
theorem glue_table : ∀ i, edge i*normal (Hexagonal.target i).1 true (Hexagonal.target i).2*(edge i).adj =
    Quat.scale ⟨-1,0,0⟩ (normal (Hexagonal.origin i).1 true (Hexagonal.origin i).2) := by decide +kernel

#print axioms Int3.pos
#print axioms frame_exists
#print axioms table_det
end
end Klein.Order
