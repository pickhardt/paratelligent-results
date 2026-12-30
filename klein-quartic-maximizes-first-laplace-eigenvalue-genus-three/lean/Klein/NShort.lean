import NClasses
import NTally
import Mathlib.Data.Complex.ExponentialBounds
import NClosed

/-! # The primitive geodesics of the quartic below length 5.2
There are exactly 21, all of length `8s`. -/
namespace Klein.Order
open Stability.Tiles.Triangulation
open Hurwitz (eta)
open Klein.Fuchs Klein.Primitive Klein.Primitive.Lifted
open Quat
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

/-! ### Elements of the group as quaternions -/

theorem unit_mat {q : Quat} (n : q.nrd = ⟨1,0,0⟩) : q.mat.det = 1 := by rw [mat_det,n]; simp [Int3.real]
theorem level_mem {q : Quat} (n : q.nrd = ⟨1,0,0⟩) (l : Level q) : q.mat ∈ KSV.principalGroup := by
  obtain ⟨r,rfl⟩ := level_root l; exact lift_mem n
theorem mem_level {m : SplitMatrix} (h : m ∈ KSV.principalGroup) : ∃ q : Quat, q.nrd = ⟨1,0,0⟩ ∧ Level q ∧ q.mat = m := by
  rw [KSV.same] at h
  obtain ⟨d,_,⟨_,⟨a,b,c,rfl⟩,_,⟨a1,b1,c1,rfl⟩,_,⟨a2,b2,c2,rfl⟩,_,⟨a3,b3,c3,rfl⟩,rfl⟩,rfl⟩ := h
  have e : (lift ⟨⟨a,b,c⟩,⟨a1,b1,c1⟩,⟨a2,b2,c2⟩,⟨a3,b3,c3⟩⟩).mat = 1+(2-eta) • realSplit
      ((a:ℝ)+b*eta+c*eta^2,(a1:ℝ)+b1*eta+c1*eta^2,(a2:ℝ)+b2*eta+c2*eta^2,(a3:ℝ)+b3*eta+c3*eta^2) := by
    rw [lift,mat_add,mat_one,mat_scale]
    congr 2; simp only [Int3.real]; push_cast; ring
  refine ⟨_,real_inj ?_,level_lift _,e⟩
  rw [←mat_det,e,d]; simp [Int3.real]

theorem element (γ : quartic.Δ) : ∃ q : Quat, q.nrd = ⟨1,0,0⟩ ∧ Level q ∧ ∀ p, γ.val p = ad q.mat p := by
  obtain ⟨L,m,hm,e⟩ := γ
  obtain ⟨q,n,l,rfl⟩ := mem_level hm
  exact ⟨q,n,l,e⟩
def make (q : Quat) (n : q.nrd = ⟨1,0,0⟩) (l : Level q) : quartic.Δ := ⟨adLin q.mat (unit_mat n),quartic_mem (level_mem n l)⟩
theorem make_val (q n l p) : (make q n l).val p = ad q.mat p := rfl

/-- Only scalars act trivially. -/
theorem scalar_of_trivial {m : SplitMatrix} (d : m.det = 1) (h : ∀ p, ad m p = p) : m = 1 ∨ m = -1 := by
  have com (p : Space) : m*pure3 p = pure3 p*m := by
    have k := congrArg pure3 (h p)
    rw [ad,pure_vec] at k
    · calc m*pure3 p = m*pure3 p*(m.adjugate*m) := by rw [Matrix.adjugate_mul,d,one_smul,mul_one]
        _ = (m*pure3 p*m.adjugate)*m := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [k]
    · rw [Matrix.trace_mul_comm,←Matrix.mul_assoc,Matrix.adjugate_mul,d,one_smul,one_mul]
      simp [pure3,Matrix.trace_fin_two]
  have a := com (1,0,0); have b := com (0,1,0)
  have a0 := congrFun (congrFun a 0) 0; have a1 := congrFun (congrFun a 0) 1
  have b0 := congrFun (congrFun b 0) 0
  simp [pure3,Matrix.mul_apply,Fin.sum_univ_two] at a0 a1 b0
  rw [Matrix.det_fin_two] at d
  have z : m 0 1 = 0 := by linarith
  have w : m 1 0 = 0 := by linarith
  have s : (m 0 0-1)*(m 0 0+1) = 0 := by rw [z,←a1] at d; linarith
  rcases mul_eq_zero.mp s with s|s
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [z,w] <;> linarith
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [z,w] <;> linarith

/-- Units of the same trace with the same action are equal. -/
theorem same_action {p q : Quat} (np : p.nrd = ⟨1,0,0⟩) (nq : q.nrd = ⟨1,0,0⟩) (tp : p.trace = least) (tq : q.trace = least)
    (h : ∀ x, ad p.mat x = ad q.mat x) : p = q := by
  have dq := unit_mat nq
  have c := scalar_of_trivial (m:=q.mat.adjugate*p.mat) (by rw [Matrix.det_mul,adj_det dq,unit_mat np,one_mul])
    (fun x => by rw [ad_mul,h,←ad_mul,Matrix.adjugate_mul,dq,one_smul,ad_one])
  have e : p.mat = q.mat*(q.mat.adjugate*p.mat) := by rw [←Matrix.mul_assoc,Matrix.mul_adjugate,dq,one_smul,one_mul]
  rcases c with c|c
  · apply mat_inj; rw [e,c,mul_one]
  · exfalso
    have t := congrArg Matrix.trace e
    rw [c,mul_neg,mul_one,Matrix.trace_neg,mat_trace,mat_trace,tp,tq] at t
    have := least_real; nlinarith

/-! ### Lengths and traces -/

theorem displacement {m : SplitMatrix} (h : m.det = 1) {p : Space} (n : lor p p = 1) :
    lor p (ad m p) = 2*(m.trace^2/4)-1+2*lor (vec m) p^2 := by
  rw [Matrix.det_fin_two] at h
  obtain ⟨t,x,y⟩ := p
  simp only [lor,dot] at n
  rw [Matrix.trace_fin_two]
  simp only [ad,vec,pure3,lor,dot,Matrix.mul_apply,Fin.sum_univ_two,Matrix.adjugate_fin_two,Matrix.of_apply,Matrix.cons_val',
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.empty_val',Matrix.cons_val_fin_one,Matrix.head_fin_const]
  linear_combination ((m 0 0+m 1 1)^2/4+(m 0 0-m 1 1)^2/4+m 0 1*m 1 0)*n-h*(1:ℝ)

/-- A hyperbolic element has a point on its axis. -/
theorem on_axis {m : SplitMatrix} (h : m.det = 1) (big : 4 < m.trace^2) : ∃ p, lor p p = 1 ∧ lor (vec m) p = 0 := by
  rw [Matrix.det_fin_two] at h; rw [Matrix.trace_fin_two] at big
  have s : 0 < (vec m).2.1^2+(vec m).2.2^2-(vec m).1^2 := by simp only [vec]; nlinarith
  generalize vec m = n at *
  obtain ⟨a,b,c⟩ := n
  simp only at s
  have r : 0 < b^2+c^2 := by nlinarith [sq_nonneg a]
  let k := √((b^2+c^2)*(b^2+c^2-a^2))
  have kk : k^2 = (b^2+c^2)*(b^2+c^2-a^2) := Real.sq_sqrt (by have : 0 < b^2+c^2-a^2 := by linarith
                                                              positivity)
  have kp : k ≠ 0 := by intro z; rw [z] at kk; have : 0 < (b^2+c^2)*(b^2+c^2-a^2) := mul_pos r (by linarith)
                        nlinarith
  refine ⟨((b^2+c^2)/k,a*b/k,a*c/k),?_,?_⟩
  · simp only [lor,dot]; field_simp; linear_combination -kk
  · simp only [lor,dot]; field_simp; ring

theorem length_trace {m : SplitMatrix} (h : m.det = 1) (big : 4 < m.trace^2) {L : Lin} (hL : Lorentz L) {d : ℝ}
    (k : ∀ p, ad m (L p) = L (boost d p)) : Real.cosh d = m.trace^2/2-1 := by
  have one : 1 ≤ Real.cosh d := Real.one_le_cosh d
  apply le_antisymm
  · obtain ⟨p,n,z⟩ := on_axis h big
    obtain ⟨q,rfl⟩ := L.surjective p
    have e := displacement h n
    rw [z,k,hL.inner] at e; rw [hL.inner] at n
    obtain ⟨t,x,y⟩ := q
    simp only [lor,dot,boost] at e n
    nlinarith [mul_nonneg (sub_nonneg.mpr one) (sq_nonneg y)]
  · have b : lor (L base) (L base) = 1 := by rw [hL.inner]; simp [lor,dot,base]
    have e := displacement h b
    rw [k,hL.inner] at e
    simp only [lor,dot,boost,base] at e
    nlinarith [sq_nonneg (lor (vec m) (L base))]

/-! ### The least traces -/

theorem trace_at {e : ℝ} (h : Root e) (s : (e^2+e-1)^2 ≤ 1.6) {p : Quat} (n : p.nrd = ⟨1,0,0⟩) : |p.trace.at e| ≤ 2 := by
  have k := nrd_at h p
  rw [n,show (⟨1,0,0⟩ : Int3).at e = 1 by simp [Int3.at]] at k
  have t : T.at e = e^2+e-1 := by simp only [T,Int3.at]; push_cast; ring
  have f : p.trace.at e = 2*p.a.at e+p.c.at e-(e^2+e-1)*p.d.at e := by
    simp only [Quat.trace,at_add,at_neg,at_mul h,t]; ring
  rw [f]
  clear f t
  generalize e^2+e-1 = t at *
  generalize p.a.at e = a at *; generalize p.b.at e = b at *
  generalize p.c.at e = c at *; generalize p.d.at e = d at *
  refine abs_le_of_sq_le_sq ?_ (by norm_num)
  nlinarith [sq_nonneg (2*b+t*c+d),mul_nonneg (by linarith : 0 ≤ 3-t^2) (add_nonneg (sq_nonneg c) (sq_nonneg d))]

def cut (N : Int3) : Int3 := ⟨2,0,0⟩+ -((⟨4,-4,1⟩ : Int3)*N)
def tight (a : Int3) : Bool := |a.x*10000+a.y*12470+a.z*15550| ≤ 135908 && |a.x*10000-4450*a.y+1981*a.z| ≤ 20060 &&
  |a.x*10000-18019*a.y+32470*a.z| ≤ 20060
theorem cut_table : ∀ x ∈ Finset.Icc (-9:ℤ) 9, ∀ y ∈ Finset.Icc (-15:ℤ) 15, ∀ z ∈ Finset.Icc (-7:ℤ) 7,
    tight (cut ⟨x,y,z⟩) = true → cut ⟨x,y,z⟩ = least ∨ cut ⟨x,y,z⟩ = ⟨2,0,0⟩ := by decide +kernel

theorem trace_cut {q : Quat} (n : q.nrd = ⟨1,0,0⟩) (l : Level q) : ∃ N, q.trace = cut N := by
  obtain ⟨r,rfl⟩ := level_root l
  refine ⟨r.nrd,real_inj ?_⟩
  have k := nrd_at root_eta (lift r)
  have k' := nrd_at root_eta r
  rw [n,show (⟨1,0,0⟩ : Int3).at eta = 1 by simp [Int3.at]] at k
  simp only [at_eta] at k k'
  have a : (lift r).a.real = 1+(2-eta)*r.a.real := by
    change ((⟨1,0,0⟩ : Int3)+(⟨2,-1,0⟩ : Int3)*r.a).real = _; rw [Int3.real_add,Int3.real_mul]; simp [Int3.real]; left; ring
  have z (x : Int3) : ((⟨0,0,0⟩ : Int3)+(⟨2,-1,0⟩ : Int3)*x).real = (2-eta)*x.real := by
    rw [Int3.real_add,Int3.real_mul]; simp [Int3.real]; left; ring
  have b : (lift r).b.real = (2-eta)*r.b.real := z _
  have c : (lift r).c.real = (2-eta)*r.c.real := z _
  have d : (lift r).d.real = (2-eta)*r.d.real := z _
  have e : (cut r.nrd).real = 2-(2-eta)^2*r.nrd.real := by
    rw [cut,Int3.real_add,Int3.real_neg,Int3.real_mul]
    have h2 : (⟨2,0,0⟩ : Int3).real = 2 := by simp [Int3.real]
    have h4 : (⟨4,-4,1⟩ : Int3).real = (2-eta)^2 := by simp only [Int3.real]; push_cast; ring
    rw [h2,h4]; ring
  rw [trace_real,e,a,c,d,k']
  rw [a,b,c,d] at k
  linear_combination -k

theorem trace_cases {q : Quat} (n : q.nrd = ⟨1,0,0⟩) (l : Level q) :
    q.trace = least ∨ q.trace = ⟨2,0,0⟩ ∨ 13.59 ≤ |q.trace.real| := by
  by_cases far : 13.59 ≤ |q.trace.real|
  · exact .inr (.inr far)
  have far := lt_of_not_ge far
  obtain ⟨N,hN⟩ := trace_cut n l
  obtain ⟨u,v,ru,rv,hu,hv⟩ := conjugates
  have u2 : 0.198 < u^2 ∧ u^2 < 0.1982 := ⟨by nlinarith,by nlinarith⟩
  have v2 : 3.2468 < v^2 ∧ v^2 < 3.2473 := ⟨by nlinarith,by nlinarith⟩
  have tu := trace_at ru (by nlinarith) n
  have tv := trace_at rv (by nlinarith) n
  obtain ⟨l1,m1⟩ := eta_bounds
  norm_num at l1 m1
  have e2 : 1.55495 < eta^2 ∧ eta^2 < 1.55497 := ⟨by nlinarith,by nlinarith⟩
  have val (e : ℝ) (he : Root e) : (cut N).at e = 2-(2-e)^2*N.at e := by
    rw [cut,at_add,at_neg,at_mul he]; simp only [Int3.at]; push_cast; ring
  have bound (e X Y c : ℝ) (he : Root e) (hc : 0 < c) (h1 : c ≤ (2-e)^2) (h : |(cut N).at e| ≤ X) (hy : X+2 ≤ c*Y) : |N.at e| ≤ Y := by
    rw [val e he] at h
    have : (2-e)^2*|N.at e| ≤ X+2 := by
      rw [←abs_of_nonneg (sq_nonneg (2-e)),←abs_mul,show (2-e)^2*N.at e = 2-(2-(2-e)^2*N.at e) by ring]
      refine (abs_sub _ _).trans ?_
      norm_num; linarith
    have := mul_le_mul_of_nonneg_right h1 (abs_nonneg (N.at e))
    exact le_of_mul_le_mul_left (by linarith) hc
  rw [hN] at far tu tv ⊢
  have b1 := bound eta 13.59 27.6 0.5669 root_eta (by norm_num) (by nlinarith) far.le (by norm_num)
  have b2 := bound u 2 0.7 5.9 ru (by norm_num) (by nlinarith) tu (by norm_num)
  have b3 := bound v 2 0.7 5.9 rv (by norm_num) (by nlinarith) tv (by norm_num)
  obtain ⟨bx,by',bz⟩ := coordinate_box hu hv b1 b2 b3
  have range (n K : ℤ) (h : |(n:ℝ)| < K+1) : n ∈ Finset.Icc (-K) K := by
    rw [abs_lt] at h
    have h1 : -(K+1) < n := by exact_mod_cast (by push_cast; linarith [h.1] : ((-(K+1) : ℤ):ℝ) < n)
    have h2 : n < K+1 := by exact_mod_cast h.2
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have tt : tight (cut N) = true := by
    clear bx by' bz b1 b2 b3 bound val hN
    obtain ⟨cx,cy,cz⟩ := coordinate_box hu hv far.le tu tv
    generalize cut N = a at *
    obtain ⟨x,y,z⟩ := a
    simp only [Int3.real] at far
    simp only [Int3.at] at tu tv
    have yb : |(y:ℝ)| ≤ 13 := by norm_num at *; linarith
    have zb : |(z:ℝ)| ≤ 5 := by norm_num at *; linarith
    have err (p q r s C t w : ℝ) (hr : |r-p| ≤ s) (hs : |t-q| ≤ w) (ht : |(x:ℝ)+y*p+z*q| ≤ C) :
        |(x:ℝ)+y*r+z*t| ≤ C+(13*s+5*w) := by
      have e : (x:ℝ)+y*r+z*t = ((x:ℝ)+y*p+z*q)+(y*(r-p)+z*(t-q)) := by ring
      rw [e]
      refine (abs_add _ _).trans (add_le_add ht ((abs_add _ _).trans ?_))
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul yb hr (abs_nonneg _) (by norm_num)) (mul_le_mul zb hs (abs_nonneg _) (by norm_num))
    have e1 := err eta (eta^2) 1.247 0.00003 13.59 1.555 0.00005 (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith [e2.2],by linarith [e2.1]⟩) far.le
    have e2 := err u (u^2) (-0.445) 0.0001 2 0.1981 0.0001 (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩) tu
    have e3 := err v (v^2) (-1.8019) 0.0001 2 3.247 0.0003 (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩) tv
    have fin (r : ℝ) (n C : ℤ) (hr : (n:ℝ) = 10000*r) (h : |r| ≤ C/10000) : |n| ≤ C := by
      have : |(n:ℝ)| ≤ C := by rw [hr,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 10000)]; linarith
      exact_mod_cast this
    simp only [tight,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨fin (x+y*1.247+z*1.555) _ 135908 (by push_cast; ring) (e1.trans (by norm_num)),
      fin (x+y*(-0.445)+z*0.1981) _ 20060 (by push_cast; ring) (e2.trans (by norm_num))⟩,
      fin (x+y*(-1.8019)+z*3.247) _ 20060 (by push_cast; ring) (e3.trans (by norm_num))⟩
  rcases cut_table N.x (range _ 9 (by push_cast; norm_num at *; linarith)) N.y (range _ 15 (by push_cast; norm_num at *; linarith))
    N.z (range _ 7 (by push_cast; norm_num at *; linarith)) tt with h|h
  · exact .inl h
  · exact .inr (.inl h)

/-! ### The primitive geodesics -/

theorem cosh_eight : Real.cosh (8*Klein.Hexagonal.scale) = least.real^2/2-1 := by
  have h : Real.cosh (4*Klein.Hexagonal.scale) = (2+3*eta+eta^2)/2 := hC
  rw [show 8*Klein.Hexagonal.scale = 2*(4*Klein.Hexagonal.scale) by ring,Real.cosh_two_mul,Real.sinh_sq,h]
  simp only [least,Int3.real]; push_cast; ring

theorem length_unique {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : Real.cosh a = Real.cosh b) : a = b := by
  rcases lt_trichotomy a b with c|c|c
  · have : Real.cosh a < Real.cosh b := Real.cosh_lt_cosh.mpr (by rwa [abs_of_pos ha,abs_of_pos hb])
    linarith
  · exact c
  · have : Real.cosh b < Real.cosh a := Real.cosh_lt_cosh.mpr (by rwa [abs_of_pos ha,abs_of_pos hb])
    linarith

theorem cosh_cut : Real.cosh 5.2 ≤ 91.2 := by
  have h1 : Real.exp 5.2 ≤ 182 := by
    rw [show (5.2:ℝ) = (5:ℕ)*1+0.2 by norm_num,Real.exp_add,Real.exp_nat_mul]
    have a := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 5
    have b : Real.exp 0.2 ≤ 1.2215 := by
      refine (Real.exp_bound' (x:=0.2) (by norm_num) (by norm_num) (n:=5) (by norm_num)).trans ?_
      norm_num [Finset.sum_range_succ,Nat.factorial]
    refine (mul_le_mul a b (Real.exp_pos _).le (by positivity)).trans (by norm_num)
  have h2 : Real.exp (-5.2) ≤ 0.4 := by
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp (5.2:ℝ)]
  rw [Real.cosh_eq]; linarith

/-- The translation length of an element of the group. -/
theorem length_cases {γ : quartic.Δ} {q : Quat} (n : q.nrd = ⟨1,0,0⟩) (l : Level q) (e : ∀ p, γ.val p = ad q.mat p)
    {L : Lin} (hL : Lorentz L) {d : ℝ} (hd : 0 < d) (k : ∀ p, γ.val (L p) = L (boost d p)) :
    (q.trace = least ∧ d = 8*Klein.Hexagonal.scale) ∨ 5.2 ≤ d := by
  have k' (p : Space) : ad q.mat (L p) = L (boost d p) := (e _).symm.trans (k p)
  have mt := mat_trace q
  rcases trace_cases n l with t|t|t
  · left; refine ⟨t,length_unique hd (mul_pos (by norm_num) Klein.Hexagonal.scale_pos) ?_⟩
    rw [t] at mt
    rw [cosh_eight,length_trace (unit_mat n) (by rw [mt]; linarith [least_real.2]) hL k',mt]
  · exfalso
    rcases trace_gap (level_mem n l) with g|g
    · have u : upper Lifted.base := by constructor <;> simp [lor,dot,Lifted.base]
      have := k' Lifted.base
      rw [g] at this
      exact boost_moves hd.ne' u (L.injective this).symm
    · rw [mt,t] at g
      have : 1 < Real.cosh (4*Klein.Hexagonal.scale) := C_big
      simp only [Int3.real] at g; norm_num at g; linarith [(abs_le.mp g).2]
  · right
    have s : 13.59^2 ≤ q.trace.real^2 := by rw [←sq_abs q.trace.real]; exact pow_le_pow_left₀ (by norm_num) t 2
    have c := length_trace (unit_mat n) (by rw [mt]; norm_num at *; linarith) hL k'
    rw [mt] at c
    refine le_of_not_gt fun low => ?_
    have cc : Real.cosh d < Real.cosh 5.2 := Real.cosh_lt_cosh.mpr (show |d| < |(5.2:ℝ)| by rw [abs_of_pos hd,abs_of_pos (by norm_num)]; exact low)
    have := cosh_cut
    norm_num at s; linarith

variable {l : ℕ → ℝ} (G : Geodesics quartic l)

theorem axis_cases (i : ℕ) : ∃ q : Quat, q.nrd = ⟨1,0,0⟩ ∧ Level q ∧ (∀ p, (G.axis i).val p = ad q.mat p) ∧
    ((q.trace = least ∧ l i = 8*Klein.Hexagonal.scale) ∨ 5.2 ≤ l i) := by
  obtain ⟨q,n,lv,e⟩ := element (G.axis i)
  exact ⟨q,n,lv,e,length_cases n lv e (G.posed i) (G.positive i) (G.shift i)⟩

def curveElement (j : Fin 21) : quartic.Δ := make (curve j true) (curve_norm j true) (curve_level j true)
theorem curve_adj (j : Fin 21) (e : Bool) : (curve j e).adj = curve j (!e) := by
  cases e <;> simp only [curve,adj_mul,adj_adj,Bool.not_true,Bool.not_false] <;> simp [adj_adj,q_assoc]

theorem make_mul {p q : Quat} (np lp nq lq n l) : make (p*q) n l = make p np lp*make q nq lq := by
  apply Subtype.ext; refine ContinuousLinearEquiv.ext (funext fun x => ?_)
  change ad (p*q).mat x = ad p.mat (ad q.mat x)
  rw [mat_mul,ad_mul]
theorem make_adj {p : Quat} (np lp n l) : make p.adj n l = (make p np lp)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one]
  apply Subtype.ext; refine ContinuousLinearEquiv.ext (funext fun x => ?_)
  change ad p.adj.mat (ad p.mat x) = x
  rw [←ad_mul,←mat_mul,(adj_mul_self np).1,mat_one,ad_one]

theorem scale_bounds : 3.93594 ≤ 8*Klein.Hexagonal.scale ∧ 8*Klein.Hexagonal.scale ≤ 3.93595 := by
  have h := cosh_eight
  obtain ⟨l1,m1⟩ := eta_bounds
  norm_num at l1 m1
  have v : least.real = -(2+3*eta+eta^2) := by simp [least,Int3.real]; ring
  have e1 : 7.295896 ≤ 2+3*eta+eta^2 := by nlinarith
  have e2 : 2+3*eta+eta^2 ≤ 7.295898 := by nlinarith
  rw [v,neg_sq] at h
  have h1 : 25.61504 ≤ Real.cosh (8*Klein.Hexagonal.scale) := by rw [h]; nlinarith
  have h2 : Real.cosh (8*Klein.Hexagonal.scale) ≤ 25.61507 := by rw [h]; nlinarith
  have sp : 0 < 8*Klein.Hexagonal.scale := mul_pos (by norm_num) Klein.Hexagonal.scale_pos
  have a := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 4
  have b := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 4
  rw [←Real.exp_nat_mul] at a b
  norm_num at a b
  have ex (t : ℝ) : Real.exp 4 = Real.exp (4-t)*Real.exp t := by rw [←Real.exp_add]; congr 1; ring
  have p1 : 1.066156 ≤ Real.exp 0.06406 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 5)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have p2 : Real.exp 0.06405 ≤ 1.066146 := by
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n:=5) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ,Nat.factorial]
  have q1 := ex 0.06406
  have q2 := ex 0.06405
  have g1 := Real.exp_pos (4-0.06406)
  have g2 := Real.exp_pos (4-0.06405)
  rw [show (4:ℝ)-0.06406 = 3.93594 by norm_num] at q1 g1
  rw [show (4:ℝ)-0.06405 = 3.93595 by norm_num] at q2 g2
  have r1 : Real.exp 3.93594 ≤ 51.2103 := by
    have := mul_le_mul_of_nonneg_left p1 g1.le
    linarith
  have r2 : 51.21076 ≤ Real.exp 3.93595 := by
    have := mul_le_mul_of_nonneg_left p2 g2.le
    linarith
  have r3 : Real.exp 3.93595 ≤ 51.25 := by
    have : 1.066 ≤ Real.exp 0.06405 := by linarith [Real.add_one_le_exp (0.06405:ℝ),Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.06405)]
    have := mul_le_mul_of_nonneg_left this g2.le
    linarith
  have r4 : 51.1 ≤ Real.exp 3.93594 := by
    have : Real.exp 0.06406 ≤ 1.0662 := by
      refine (Real.exp_bound' (by norm_num) (by norm_num) (n:=5) (by norm_num)).trans ?_
      norm_num [Finset.sum_range_succ,Nat.factorial]
    have := mul_le_mul_of_nonneg_left this g1.le
    linarith
  have s1 : Real.exp (-3.93594) ≤ 0.0196 := by
    rw [Real.exp_neg,inv_le_comm₀ g1 (by norm_num)]; refine le_trans ?_ r4; norm_num
  have s2 : 0.0195 ≤ Real.exp (-3.93595) := by
    rw [Real.exp_neg,le_inv_comm₀ (by norm_num) g2]; refine r3.trans ?_; norm_num
  constructor
  · refine le_of_not_gt fun low => ?_
    have c : Real.cosh (8*Klein.Hexagonal.scale) < Real.cosh 3.93594 :=
      Real.cosh_lt_cosh.mpr (by rwa [abs_of_pos sp,abs_of_pos (by norm_num)])
    rw [Real.cosh_eq 3.93594] at c; linarith
  · refine le_of_not_gt fun low => ?_
    have c : Real.cosh 3.93595 < Real.cosh (8*Klein.Hexagonal.scale) :=
      Real.cosh_lt_cosh.mpr (by rwa [abs_of_pos sp,abs_of_pos (by norm_num)])
    rw [Real.cosh_eq 3.93595] at c; linarith

/-! ### The count -/

/-- A shortest element of the group is conjugate to a curve or its inverse. -/
theorem element_class {γ : quartic.Δ} {q : Quat} (n : q.nrd = ⟨1,0,0⟩) (l : Level q) (e : ∀ p, γ.val p = ad q.mat p)
    (t : q.trace = least) : ∃ (D : quartic.Δ) (j : Fin 21) (s : ℤ), (s = 1 ∨ s = -1) ∧ γ = D*curveElement j^s*D⁻¹ := by
  obtain ⟨δ,j,b,dn,dl,h⟩ := classify n t l
  have an : δ.adj.nrd = ⟨1,0,0⟩ := by rw [nrd_adj,dn]
  have al : Level δ.adj := by
    have := level_mem dn dl
    rw [KSV.same] at this
    obtain ⟨q',_,l',e'⟩ := mem_level (KSV.same ▸ level_adj this)
    rw [show δ.adj = q' from mat_inj (by rw [adj_mat,e'])]; exact l'
  refine ⟨make δ dn dl,j,if b then 1 else -1,by cases b <;> simp,?_⟩
  have g : γ = make δ dn dl*make (curve j b) (curve_norm j b) (curve_level j b)*(make δ dn dl)⁻¹ := by
    rw [←make_adj dn dl an al]
    apply Subtype.ext; refine ContinuousLinearEquiv.ext (funext fun x => ?_)
    change γ.val x = ad δ.mat (ad (curve j b).mat (ad δ.adj.mat x))
    rw [e,h,mat_mul,mat_mul,ad_mul,ad_mul]
  rw [g]; congr 2
  cases b
  · have k := make_adj (curve_norm j true) (curve_level j true) (by rw [nrd_adj]; exact curve_norm j true)
      (by rw [curve_adj]; exact curve_level j _)
    simp only [Bool.false_eq_true,if_false,zpow_neg_one,curveElement]
    rw [←k]; congr 1; exact (curve_adj j true).symm
  · simp [curveElement]

/-- Different curves are not conjugate, even after inversion. -/
theorem element_distinct {D : quartic.Δ} {j k : Fin 21} {s : ℤ} (hs : s = 1 ∨ s = -1)
    (h : curveElement j = D*curveElement k^s*D⁻¹) : j = k := by
  obtain ⟨δ,dn,dl,de⟩ := element D
  have inv (x : Space) : (D⁻¹).val x = ad δ.adj.mat x := by
    apply D.val.injective
    rw [de,de,←ad_mul,←mat_mul,(adj_mul_self dn).2,mat_one,ad_one,←de]
    exact D.val.apply_symm_apply x
  have pw : ∃ f, ∀ x, (curveElement k^s).val x = ad (curve k f).mat x := by
    rcases hs with rfl|rfl
    · exact ⟨true,fun x => by rw [zpow_one]; rfl⟩
    · refine ⟨false,fun x => ?_⟩
      have m := make_adj (curve_norm k true) (curve_level k true) (by rw [nrd_adj]; exact curve_norm k true)
        (by rw [curve_adj]; exact curve_level k _)
      rw [zpow_neg_one,curveElement,←m]; change ad (curve k true).adj.mat x = _; rw [curve_adj]; rfl
  obtain ⟨f,hf⟩ := pw
  refine distinct (e:=true) (f:=f) dn dl (same_action (curve_norm _ _) ?_ (curve_trace _ _) ?_ fun x => ?_)
  · rw [nrd_mul,nrd_mul,nrd_adj,dn,curve_norm]; decide
  · have := conj_trace (h:=δ.adj) (by rw [nrd_adj,dn]) (curve k f)
    rw [adj_adj] at this; rw [this]; exact curve_trace _ _
  · have := congrArg (fun γ : quartic.Δ => γ.val x) h
    change ad (curve j true).mat x = D.val ((curveElement k^s).val ((D⁻¹).val x)) at this
    rw [this,inv,hf,de,mat_mul,mat_mul,ad_mul,ad_mul]

theorem curve_ne (j : Fin 21) : curveElement j ≠ 1 := by
  intro h
  have := element_distinct (D:=1) (j:=j) (k:=j+1) (s:=1) (.inl rfl)
  have t := displacement (unit_mat (curve_norm j true)) (p:=Lifted.base) (by simp [lor,dot,Lifted.base])
  have k : ad (curve j true).mat Lifted.base = Lifted.base := congrArg (fun γ : quartic.Δ => γ.val Lifted.base) h
  rw [k,mat_trace,curve_trace] at t
  have : lor Lifted.base Lifted.base = 1 := by simp [lor,dot,Lifted.base]
  rw [this] at t
  nlinarith [least_real.2,sq_nonneg (lor (vec (curve j true).mat) Lifted.base)]

include G in
theorem least_length (i : ℕ) : 8*Klein.Hexagonal.scale ≤ l i := by
  obtain ⟨q,-,-,-,h|h⟩ := axis_cases G i
  · exact h.2.ge
  · linarith [scale_bounds.2]

/-- Each of the 21 curves is a listed geodesic. -/
theorem curve_listed (j : Fin 21) : ∃ (i : ℕ) (D : quartic.Δ) (s : ℤ), (s = 1 ∨ s = -1) ∧ l i = 8*Klein.Hexagonal.scale ∧
    curveElement j = D*G.axis i^s*D⁻¹ := by
  obtain ⟨i,n,b,hn,e⟩ := G.powers _ (curve_ne j)
  have hL : Lorentz ((G.pose i).trans b.val) := (G.posed i).trans (quartic.lorentz _ b.property)
  have k (p : Space) : ad (curve j true).mat ((G.pose i).trans b.val p) = (G.pose i).trans b.val (boost (n*l i) p) := by
    change (curveElement j).val (b.val (G.pose i p)) = _
    rw [e]
    change b.val ((G.axis i^n).val (b.val.symm (b.val (G.pose i p)))) = _
    rw [b.val.symm_apply_apply,G.shift_pow]; rfl
  have mt := mat_trace (curve j true)
  rw [curve_trace] at mt
  have c := length_trace (unit_mat (curve_norm j true)) (by rw [mt]; linarith [least_real.2]) hL k
  rw [mt,←cosh_eight,←Real.cosh_abs] at c
  have pos := G.positive i
  have ll := least_length G i
  have sp : 0 < 8*Klein.Hexagonal.scale := mul_pos (by norm_num) Klein.Hexagonal.scale_pos
  have nn : (1:ℝ) ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have f := length_unique (abs_pos.mpr (mul_ne_zero (by exact_mod_cast hn) pos.ne')) sp c
  rw [abs_mul,abs_of_pos pos] at f
  have li : l i = 8*Klein.Hexagonal.scale := le_antisymm (by nlinarith) ll
  have a1 : |(n:ℝ)| = 1 := by
    rw [li] at f; exact mul_right_cancel₀ sp.ne' (f.trans (one_mul _).symm)
  have a2 : |n| = 1 := by exact_mod_cast a1
  exact ⟨i,b,n,(abs_eq one_pos.le).mp a2,li,e⟩

include G in
/-- The quartic has exactly 21 shortest geodesics, and no other primitive geodesic of length below 5.2. -/
theorem short_list : Exact.ShortList l (8*Klein.Hexagonal.scale) := by
  classical
  refine ⟨scale_bounds.1,scale_bounds.2,?_⟩
  choose f D s hs hl hf using curve_listed G
  have inj : Function.Injective f := fun j k h => by
    have a := hf j; have b := hf k
    rw [h] at a
    have c : G.axis (f k) = (D k)⁻¹*curveElement k^(s k)*(D k) := by
      rcases hs k with t|t <;> rw [b,t] <;> group
    refine element_distinct (D:=D j*(D k)⁻¹) (s:=s k*s j) (by rcases hs j with t|t <;> rcases hs k with u|u <;> simp [t,u]) ?_
    rw [a,c]
    rcases hs j with t|t <;> rw [t] <;> rcases hs k with u|u <;> rw [u] <;> group
  refine ⟨Finset.univ.image f,by rw [Finset.card_image_of_injective _ inj]; rfl,fun i hi => ?_,fun i hi => ?_⟩
  · obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp hi; exact hl j
  · obtain ⟨q,n,lv,e,⟨t,-⟩|h⟩ := axis_cases G i
    · exfalso
      obtain ⟨B,j,r,hr,g⟩ := element_class n lv e t
      apply hi
      refine Finset.mem_image.mpr ⟨j,Finset.mem_univ _,G.separate (f j) i (B*D j) (s j*r) ?_ ?_⟩
      · rcases hs j with t|t <;> rcases hr with u|u <;> simp [t,u]
      · rw [g,hf j]
        rcases hs j with t|t <;> rw [t] <;> rcases hr with u|u <;> rw [u] <;> group
    · exact h

#print axioms short_list
end
end Klein.Order
