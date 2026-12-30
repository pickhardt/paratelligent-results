import NOnce
import NSymmetry
import NOrder
import CKReference

/-! # The group of the quartic on the hyperboloid
A matrix of determinant one acts on the traceless matrices by conjugation. The
determinant is the Lorentz form, so the principal congruence group of the quartic
becomes a group of Lorentz transformations. A nontrivial element moves every point by at least
`8s`, where `cosh s = 1/2+cos(2π/7)`. -/
namespace Klein.Order
open Stability.Tiles.Triangulation
open Hurwitz (eta t)
open Klein.Primitive.Lifted Klein.Fuchs
open Klein.Primitive.Lifted.Darts.Project (det3)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

/-- The traceless part of a matrix as a vector. -/
def vec (m : SplitMatrix) : Space := ((m 0 1-m 1 0)/2,(m 0 1+m 1 0)/2,(m 1 1-m 0 0)/2)
/-- The traceless matrix of a vector. -/
def pure3 (p : Space) : SplitMatrix := !![-p.2.2,p.1+p.2.1;p.2.1-p.1,p.2.2]

theorem vec_pure (p : Space) : vec (pure3 p) = p := by
  ext <;> simp [vec,pure3] <;> ring
theorem pure_vec (m : SplitMatrix) (h : m.trace = 0) : pure3 (vec m) = m := by
  rw [Matrix.trace_fin_two] at h
  ext i j; fin_cases i <;> fin_cases j <;> simp [vec,pure3] <;> linarith
theorem vec_add (m n : SplitMatrix) : vec (m+n) = vec m+vec n := by ext <;> simp [vec] <;> ring
theorem vec_smul (r : ℝ) (m : SplitMatrix) : vec (r • m) = r • vec m := by ext <;> simp [vec] <;> ring
theorem vec_one : vec 1 = 0 := by ext <;> simp [vec]

/-- The action by conjugation. -/
def ad (m : SplitMatrix) (p : Space) : Space := vec (m*pure3 p*m.adjugate)

theorem ad_vec (m n : SplitMatrix) : ad m (vec n) = vec (m*n*m.adjugate) := by
  ext <;> simp [ad,vec,pure3,Matrix.mul_apply,Fin.sum_univ_two,Matrix.adjugate_fin_two]
  · ring
  · ring
  · ring

theorem ad_mul (m n : SplitMatrix) (p : Space) : ad (m*n) p = ad m (ad n p) := by
  conv_rhs => rw [ad.eq_1 n,ad_vec]
  rw [ad,Matrix.adjugate_mul_distrib]
  congr 1; simp only [Matrix.mul_assoc]

theorem ad_one (p : Space) : ad 1 p = p := by rw [ad]; simp [vec_pure]

theorem ad_lor {m : SplitMatrix} (h : m.det = 1) (p q : Space) : lor (ad m p) (ad m q) = lor p q := by
  rw [Matrix.det_fin_two] at h
  obtain ⟨t,x,y⟩ := p
  obtain ⟨u,v,w⟩ := q
  simp only [ad,vec,pure3,lor,dot,Matrix.mul_apply,Fin.sum_univ_two,Matrix.adjugate_fin_two,Matrix.of_apply,Matrix.cons_val',
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.empty_val',Matrix.cons_val_fin_one,Matrix.head_fin_const]
  linear_combination (t*u-(x*v+y*w))*(m 0 0*m 1 1-m 0 1*m 1 0+1)*h

theorem ad_det {m : SplitMatrix} (h : m.det = 1) (p q r : Space) : det3 (ad m p) (ad m q) (ad m r) = det3 p q r := by
  rw [Matrix.det_fin_two] at h
  obtain ⟨t,x,y⟩ := p
  obtain ⟨u,v,w⟩ := q
  obtain ⟨a,b,c⟩ := r
  have e : det3 (ad m (t,x,y)) (ad m (u,v,w)) (ad m (a,b,c)) =
      (m 0 0*m 1 1-m 0 1*m 1 0)^3*det3 (t,x,y) (u,v,w) (a,b,c) := by
    simp only [ad,vec,pure3,det3,det,Matrix.mul_apply,Fin.sum_univ_two,Matrix.adjugate_fin_two,Matrix.of_apply,Matrix.cons_val',
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.empty_val',Matrix.cons_val_fin_one,Matrix.head_fin_const]
    ring
  rw [e,h]; ring

theorem ad_time {m : SplitMatrix} (h : m.det = 1) {p : Space} (u : upper p) : upper (ad m p) := by
  refine ⟨(ad_lor h p p).trans u.1,?_⟩
  obtain ⟨t,x,y⟩ := p
  obtain ⟨n,k⟩ := u
  simp only [lor,dot] at n
  simp only at k
  rw [Matrix.det_fin_two] at h
  have a : 0 < t+x := by nlinarith [sq_nonneg y,sq_nonneg (t+x),sq_nonneg (t-x)]
  have e : 2*(t+x)*(ad m (t,x,y)).1 = (m 0 0*(t+x)+m 0 1*y)^2+(m 1 0*(t+x)+m 1 1*y)^2+(m 0 1^2+m 1 1^2) := by
    simp only [ad,vec,pure3,Matrix.mul_apply,Fin.sum_univ_two,Matrix.adjugate_fin_two,Matrix.of_apply,Matrix.cons_val',
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.empty_val',Matrix.cons_val_fin_one,Matrix.head_fin_const]
    linear_combination (m 0 1^2+m 1 1^2)*n
  have pos : 0 < m 0 1^2+m 1 1^2 := by
    rcases eq_or_ne (m 0 1) 0 with z|z
    · have : m 1 1 ≠ 0 := by rintro w; rw [z,w] at h; simp at h
      positivity
    · positivity
  have : 0 < 2*(t+x)*(ad m (t,x,y)).1 := by rw [e]; positivity
  exact pos_of_mul_pos_right this (by positivity)

def adLin (m : SplitMatrix) (h : m.det = 1) : Lin := LinearEquiv.toContinuousLinearEquiv
  { toFun := ad m
    invFun := ad m.adjugate
    map_add' := fun p q => by
      rw [ad,ad,ad,←vec_add]; congr 1
      rw [show pure3 (p+q) = pure3 p+pure3 q by ext i j; fin_cases i <;> fin_cases j <;> simp [pure3] <;> ring,mul_add,add_mul]
    map_smul' := fun r p => by
      change ad m (r • p) = r • ad m p
      rw [ad,ad,←vec_smul]; congr 1
      rw [show pure3 (r • p) = r • pure3 p by ext i j; fin_cases i <;> fin_cases j <;> simp [pure3] <;> ring,Matrix.mul_smul,Matrix.smul_mul]
    left_inv := fun p => by
      rw [←ad_mul,Matrix.adjugate_mul,h,one_smul,ad_one]
    right_inv := fun p => by
      rw [←ad_mul,Matrix.mul_adjugate,h,one_smul,ad_one] }
theorem adLin_apply (m : SplitMatrix) (h : m.det = 1) (p : Space) : adLin m h p = ad m p := rfl
theorem adj_det {m : SplitMatrix} (h : m.det = 1) : m.adjugate.det = 1 := by rw [Matrix.det_adjugate,h]; simp

theorem adLin_lorentz (m : SplitMatrix) (h : m.det = 1) : Lorentz (adLin m h) where
  time p := ⟨fun k => by
    have := ad_time (adj_det h) k
    rwa [adLin_apply,←ad_mul,Matrix.adjugate_mul,h,one_smul,ad_one] at this,ad_time h⟩
  inner := ad_lor h
  volume := ad_det h

/-! ### The principal congruence group is a group -/

open KSV

theorem integers_add {x y : ℝ} (hx : x ∈ integers) (hy : y ∈ integers) : x+y ∈ integers := by
  obtain ⟨a,b,c,rfl⟩ := hx; obtain ⟨d,e,f,rfl⟩ := hy
  exact ⟨a+d,b+e,c+f,by push_cast; ring⟩
theorem integers_neg {x : ℝ} (hx : x ∈ integers) : -x ∈ integers := by
  obtain ⟨a,b,c,rfl⟩ := hx
  exact ⟨-a,-b,-c,by push_cast; ring⟩
theorem integers_mul {x y : ℝ} (hx : x ∈ integers) (hy : y ∈ integers) : x*y ∈ integers := by
  obtain ⟨a,b,c,rfl⟩ := hx; obtain ⟨d,e,f,rfl⟩ := hy
  have := Int3.real_mul ⟨a,b,c⟩ ⟨d,e,f⟩
  simp only [Int3.real] at this
  rw [←this]; exact Int3.real_mem _
theorem integers_t : t eta ∈ integers := ⟨-1,1,1,by unfold t; push_cast; ring⟩
theorem integers_two : 2-eta ∈ integers := ⟨2,-1,0,by push_cast; ring⟩

theorem order_add {m n : SplitMatrix} (hm : m ∈ order) (hn : n ∈ order) : m+n ∈ order := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ := hm; obtain ⟨e,he,f,hf,g,hg,k,hk,rfl⟩ := hn
  exact ⟨_,integers_add ha he,_,integers_add hb hf,_,integers_add hc hg,_,integers_add hd hk,by rw [←map_add]; rfl⟩
theorem order_smul {r : ℝ} (hr : r ∈ integers) {m : SplitMatrix} (hm : m ∈ order) : r • m ∈ order := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ := hm
  exact ⟨_,integers_mul hr ha,_,integers_mul hr hb,_,integers_mul hr hc,_,integers_mul hr hd,by rw [←map_smul]; rfl⟩
theorem order_mul {m n : SplitMatrix} (hm : m ∈ order) (hn : n ∈ order) : m*n ∈ order := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ := hm; obtain ⟨e,he,f,hf,g,hg,k,hk,rfl⟩ := hn
  have ht := integers_t
  have M := @integers_mul
  have N := @integers_neg
  have P := @integers_add
  rw [←realSplit_mul]
  refine ⟨_,?_,_,?_,_,?_,_,?_,rfl⟩ <;> simp only [sub_eq_add_neg]
  · exact P (P (P (P (P (M ha he) (N (M hb hf))) (N (M hc hg))) (N (M (M ht hc) hf))) (N (M hd hf))) (N (M hd hk))
  · exact P (P (P (P (P (M ha hf) (M hb he)) (M hc hf)) (M hc hk)) (N (M (M ht hd) hf))) (N (M hd hg))
  · exact P (P (P (P (P (M ha hg) (M hc he)) (N (M hb hk))) (M hc hg)) (N (M (M ht hc) hk))) (M hd hf)
  · exact P (P (P (P (P (M ha hk) (M hd he)) (M hb hg)) (N (M hc hf))) (M hd hg)) (N (M (M ht hd) hk))
theorem order_one : (1 : SplitMatrix) ∈ order :=
  ⟨1,⟨1,0,0,by simp⟩,0,⟨0,0,0,by simp⟩,0,⟨0,0,0,by simp⟩,0,⟨0,0,0,by simp⟩,realSplit_one.symm⟩
theorem mat_adj (a b c d : ℝ) : (realSplit (a,b,c,d)).adjugate = realSplit (a+c+ -(t eta*d),-b,-c,-d) := by
  change (RealQuaternion.mat (a,b,c,d)).adjugate = RealQuaternion.mat (a+c+ -(t eta*d),-b,-c,-d)
  simp only [RealQuaternion.mat,Matrix.adjugate_fin_two_of]
  generalize Real.sqrt (t eta^2-3) = r
  generalize t eta = u
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
theorem order_adj {m : SplitMatrix} (hm : m ∈ order) : m.adjugate ∈ order := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,rfl⟩ := hm
  exact ⟨_,integers_add (integers_add ha hc) (integers_neg (integers_mul integers_t hd)),_,integers_neg hb,_,integers_neg hc,_,integers_neg hd,
    mat_adj a b c d⟩

theorem level_one : (1 : SplitMatrix) ∈ level :=
  ⟨Matrix.det_one,0,by simpa using order_smul (r:=0) ⟨0,0,0,by simp⟩ order_one,by simp⟩
theorem level_mul {m n : SplitMatrix} (hm : m ∈ level) (hn : n ∈ level) : m*n ∈ level := by
  obtain ⟨d,r,hr,rfl⟩ := hm; obtain ⟨e,s,hs,rfl⟩ := hn
  refine ⟨by rw [Matrix.det_mul,d,e,one_mul],r+s+(2-eta) • (r*s),order_add (order_add hr hs) (order_smul integers_two (order_mul hr hs)),?_⟩
  simp only [add_mul,mul_add,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,smul_add]; abel
theorem level_adj {m : SplitMatrix} (hm : m ∈ level) : m.adjugate ∈ level := by
  obtain ⟨d,r,hr,rfl⟩ := hm
  refine ⟨adj_det d,_,order_adj hr,?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]

/-- The surface group of the Klein quartic: the principal congruence group of level `2-η`
of the Hurwitz order. -/
def quartic : SurfaceGroup where
  Δ := {
    carrier := {L | ∃ m, ∃ _ : m ∈ principalGroup, ∀ p, L p = ad m p}
    one_mem' := ⟨1,same ▸ level_one,fun p => (ad_one p).symm⟩
    mul_mem' := by
      rintro L M ⟨m,hm,e⟩ ⟨n,hn,f⟩
      refine ⟨m*n,?_,fun p => ?_⟩
      · rw [same] at *; exact level_mul hm hn
      · rw [ad_mul,←f,←e]; rfl
    inv_mem' := by
      rintro L ⟨m,hm,e⟩
      refine ⟨m.adjugate,?_,fun p => ?_⟩
      · rw [same] at *; exact level_adj hm
      · apply L.injective
        rw [e (ad _ p),←ad_mul,Matrix.mul_adjugate,hm.1,one_smul,ad_one]
        exact L.apply_symm_apply p }
  lorentz := by
    rintro L ⟨m,hm,e⟩
    rw [show L = adLin m hm.1 from ContinuousLinearEquiv.ext (funext e)]
    exact adLin_lorentz _ _

theorem quartic_mem {m : SplitMatrix} (h : m ∈ principalGroup) : adLin m h.1 ∈ quartic.Δ := ⟨m,h,fun _ => rfl⟩

/-! ### The displacement -/

/-- The displacement of a point is at least that on the axis. -/
theorem ad_displace {m : SplitMatrix} (h : m.det = 1) {p : Space} (u : upper p) :
    2*(m.trace^2/4)-1 ≤ lor p (ad m p) := by
  have n := u.1
  rw [Matrix.det_fin_two] at h
  obtain ⟨t,x,y⟩ := p
  simp only [lor,dot] at n
  have e : lor (t,x,y) (ad m (t,x,y)) = 2*(m.trace^2/4)-1+2*lor (vec m) (t,x,y)^2 := by
    rw [Matrix.trace_fin_two]
    simp only [ad,vec,pure3,lor,dot,Matrix.mul_apply,Fin.sum_univ_two,Matrix.adjugate_fin_two,Matrix.of_apply,Matrix.cons_val',
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.empty_val',Matrix.cons_val_fin_one,Matrix.head_fin_const]
    linear_combination ((m 0 0+m 1 1)^2/4+(m 0 0-m 1 1)^2/4+m 0 1*m 1 0)*n-h*(1:ℝ)
  rw [e]; nlinarith [sq_nonneg (lor (vec m) (t,x,y))]

theorem trace_gap {m : SplitMatrix} (h : m ∈ principalGroup) :
    (∀ p, ad m p = p) ∨ Real.cosh (4*Klein.Hexagonal.scale)^2 ≤ m.trace^2/4 := by
  rw [same] at h
  obtain ⟨q,n,rfl⟩ := (exact_level _).mp h
  have split : 3 ≤ t eta^2 := by have := Hurwitz.eta_split; exact this
  obtain ⟨f,hf⟩ := q.principal.represented split n
  have tr : (realMatrix q.principal).trace = q.principal.trace eta := by
    rw [realMatrix_entries,Matrix.trace_fin_two_of]; simp only [Hurwitz.alpha]; ring
  by_cases ne : f.origin ≠ 0 ∨ f.phase ≠ 1
  · right
    rw [tr,←q.principal.at_split split hf]
    exact Standard.deck_systole Klein.Hexagonal.polygon ⟨q,hf⟩ ne
  · left
    push_neg at ne
    have norm := (q.principal.matrix_norm split).trans n
    obtain ⟨_,o,ph⟩ := hf
    rw [ne.1] at o; rw [ne.2] at ph
    have an : q.principal.alpha eta ≠ 0 := by
      intro z; rw [z,norm_zero] at norm; nlinarith [sq_nonneg ‖q.principal.beta eta‖]
    have cn : (starRingEnd ℂ) (q.principal.alpha eta) ≠ 0 := (map_ne_zero _).mpr an
    have b : q.principal.beta eta = 0 := (div_eq_zero_iff.mp o.symm).resolve_right cn
    have a : q.principal.alpha eta = (starRingEnd ℂ) (q.principal.alpha eta) := ((div_eq_one_iff_eq cn).mp ph.symm)
    have im : (q.principal.alpha eta).im = 0 := by
      have := congrArg Complex.im a; rw [Complex.conj_im] at this; linarith
    have re : (q.principal.alpha eta).re^2 = 1 := by
      rw [b,norm_zero,Complex.sq_norm,Complex.normSq_apply,im] at norm; nlinarith
    intro p
    have m : realMatrix q.principal = (q.principal.alpha eta).re • (1 : SplitMatrix) := by
      rw [realMatrix_entries,b,im]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [m]
    have : ad ((q.principal.alpha eta).re • (1 : SplitMatrix)) p = (q.principal.alpha eta).re^2 • p := by
      rw [ad,show ((q.principal.alpha eta).re • (1 : SplitMatrix)).adjugate = (q.principal.alpha eta).re • 1 by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]]
      rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,smul_smul,vec_smul,vec_pure,sq]
    rw [this,re,one_smul]

/-- Two points identified by the group are equal or at distance at least `8s`. -/
theorem quartic_gap (q r : Klein.Hexagonal.UnitVector) (h : Klein.Hexagonal.proj quartic q = Klein.Hexagonal.proj quartic r) :
    q = r ∨ 2*Real.cosh (4*Klein.Hexagonal.scale)^2-1 ≤ Klein.Hexagonal.UnitVector.pair q r := by
  obtain ⟨⟨L,m,hm,e⟩,k⟩ := Klein.Hexagonal.proj_eq.mp h
  change L (Klein.Hexagonal.coord3 q) = _ at k
  rw [e] at k
  rcases trace_gap hm with t|t
  · left; rw [t] at k; exact Klein.Hexagonal.coord3_inj k
  · right
    have := ad_displace hm.1 (Klein.Hexagonal.coord3_upper q)
    rw [k,Klein.Hexagonal.lor_coord3] at this
    linarith

#print axioms quartic
#print axioms quartic_gap
end
end Klein.Order
