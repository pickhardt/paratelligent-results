import NConjugate
import NFit
import RCubic

/-! # Moving a short translation to the centre
The seven neighbours of a vertex of order seven of the `(2,3,7)` tiling. An element of the
order of norm one and trace `-2 cosh 4s` whose axis is far from the vertex is
conjugated by one of the neighbouring half-turns to one whose axis is nearer. The
distances are integers of `ℤ[η]` with bounded conjugates, so this stops. -/
namespace Klein.Order
open Stability.Tiles.Triangulation
open Hurwitz (eta)
open Quat Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

theorem real_inj {a b : Int3} (h : a.real = b.real) : a = b := by
  obtain ⟨x,y,z⟩ := a; obtain ⟨x',y',z'⟩ := b
  simp only [Int3.real] at h
  obtain ⟨p,q,r⟩ := cubic_unique Hurwitz.eta_spec.1 (x-x') (y-y') (z-z') (by push_cast; linear_combination h)
  ext <;> simp only <;> omega

theorem nrd_mul (p q : Quat) : (p*q).nrd = p.nrd*q.nrd := real_inj (by
  rw [Int3.real_mul,←mat_det,←mat_det,←mat_det,mat_mul,Matrix.det_mul])
theorem nrd_adj (p : Quat) : p.adj.nrd = p.nrd := real_inj (by
  rw [←mat_det,←mat_det,adj_mat,Matrix.det_adjugate]; simp)

def pivot : Quat := ⟨⟨-1,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨2,0,0⟩⟩
def hop : Fin 7 → Quat := ![⟨⟨0,0,0⟩,⟨1,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,⟨⟨-1,0,0⟩,⟨1,-1,-1⟩,⟨1,0,0⟩,⟨0,0,0⟩⟩,⟨⟨-1,1,1⟩,⟨1,1,0⟩,⟨1,-1,-1⟩,⟨0,0,0⟩⟩,⟨⟨-1,-1,0⟩,⟨-1,-1,0⟩,⟨1,1,0⟩,⟨0,0,0⟩⟩,⟨⟨1,1,0⟩,⟨-1,1,1⟩,⟨-1,-1,0⟩,⟨0,0,0⟩⟩,⟨⟨1,-1,-1⟩,⟨-1,0,0⟩,⟨-1,1,1⟩,⟨0,0,0⟩⟩,⟨⟨1,0,0⟩,⟨0,0,0⟩,⟨-1,0,0⟩,⟨0,0,0⟩⟩]
def spoke : Fin 7 → Quat := ![⟨⟨1,-1,-1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨-2,0,0⟩⟩,⟨⟨-1,1,1⟩,⟨2,2,0⟩,⟨2,-2,-2⟩,⟨0,0,0⟩⟩,⟨⟨1,3,1⟩,⟨-2,2,2⟩,⟨-2,-2,0⟩,⟨2,2,0⟩⟩,⟨⟨3,3,1⟩,⟨0,0,0⟩,⟨-2,0,0⟩,⟨0,4,2⟩⟩,⟨⟨1,3,1⟩,⟨2,-2,-2⟩,⟨2,0,0⟩,⟨0,4,2⟩⟩,⟨⟨-1,1,1⟩,⟨-2,-2,0⟩,⟨2,2,0⟩,⟨2,2,0⟩⟩,⟨⟨1,-1,-1⟩,⟨-2,0,0⟩,⟨-2,2,2⟩,⟨0,0,0⟩⟩]
theorem hop_norm : ∀ k, (hop k).nrd = ⟨1,0,0⟩ := by decide +kernel
theorem hop_spoke : ∀ k, hop k*pivot*(hop k).adj = spoke k := by decide +kernel
theorem spoke_step : ∀ k : Fin 5, spoke ⟨k+2,by omega⟩+spoke ⟨k,by omega⟩ = scale ⟨0,1,0⟩ (spoke ⟨k+1,by omega⟩+pivot) := by decide +kernel

/-- The signed distance from the vertex to the axis, up to a factor. -/
def reach (p q : Quat) : ℝ := (p*q).trace.real
theorem reach_mat (p q : Quat) : reach p q = (p.mat*q.mat).trace := by rw [reach,←mat_trace,mat_mul]
theorem reach_add (p r q : Quat) : reach (p+r) q = reach p q+reach r q := by
  rw [reach_mat,reach_mat,reach_mat,mat_add,add_mul,Matrix.trace_add]
theorem reach_scale (a : Int3) (p q : Quat) : reach (scale a p) q = a.real*reach p q := by
  rw [reach_mat,reach_mat,mat_scale,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
theorem reach_hop (k : Fin 7) (q : Quat) : reach (spoke k) q = reach pivot ((hop k).adj*q*hop k) := by
  rw [←hop_spoke,reach_mat,reach_mat]
  simp only [mat_mul]
  rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-! ### Seven directions -/

/-- A solution of the recurrence of the cosine. -/
theorem wave {f : ℕ → ℝ} {φ : ℝ} (s : sin φ ≠ 0) (rec : ∀ n < 5, f (n+2) = 2*cos φ*f (n+1)-f n) (n : ℕ) (hn : n < 7) :
    f n = f 0*cos (n*φ)+(f 1-f 0*cos φ)/sin φ*sin (n*φ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp
    | 1 => rw [Nat.cast_one,one_mul,div_mul_cancel₀ _ s]; ring
    | n+2 =>
      rw [rec n (by omega),ih (n+1) (by omega) (by omega),ih n (by omega) (by omega)]
      have a : ((n+2:ℕ):ℝ)*φ = ((n+1:ℕ):ℝ)*φ+φ := by push_cast; ring
      have b : (n:ℝ)*φ = ((n+1:ℕ):ℝ)*φ-φ := by push_cast; ring
      rw [a,b,cos_add,sin_add,cos_sub,sin_sub]; ring

/-- One of the seven directions is within `π/7` of any given one. -/
theorem nearest (a b : ℝ) : ∃ n : ℕ, n < 7 ∧ a*cos (n*(2*π/7))+b*sin (n*(2*π/7)) ≤ -(√(a^2+b^2)*cos (π/7)) ∧
    -√(a^2+b^2) ≤ a*cos (n*(2*π/7))+b*sin (n*(2*π/7)) := by
  let z : ℂ := ⟨-a,-b⟩
  let θ := Complex.arg z
  have R : ‖z‖ = √(a^2+b^2) := by
    rw [Complex.norm_def,Complex.normSq_mk]; congr 1; ring
  have ha : a = -(‖z‖*cos θ) := by rw [Complex.norm_mul_cos_arg]; simp [z]
  have hb : b = -(‖z‖*sin θ) := by rw [Complex.norm_mul_sin_arg]; simp [z]
  let m : ℤ := round (θ/(2*π/7))
  let n : ℕ := (m % 7).toNat
  have hm : 0 ≤ m % 7 := Int.emod_nonneg _ (by norm_num)
  have hn : (n:ℤ) = m % 7 := Int.toNat_of_nonneg hm
  have hq : (n:ℝ) = m-7*(m/7 : ℤ) := by
    have : (n:ℤ) = m-7*(m/7) := by rw [hn]; omega
    exact_mod_cast this
  have val : a*cos (n*(2*π/7))+b*sin (n*(2*π/7)) = -(‖z‖*cos (m*(2*π/7)-θ)) := by
    have e : (n:ℝ)*(2*π/7)-θ = (m*(2*π/7)-θ)-(m/7 : ℤ)*(2*π) := by rw [hq]; ring
    have c : cos (n*(2*π/7)-θ) = cos (m*(2*π/7)-θ) := by rw [e]; exact cos_sub_int_mul_two_pi _ _
    rw [←c,cos_sub]
    nth_rewrite 1 [ha]; nth_rewrite 1 [hb]; ring
  have pp := pi_pos
  have small : |(m:ℝ)*(2*π/7)-θ| ≤ π/7 := by
    have r := abs_sub_round (θ/(2*π/7))
    have e : (m:ℝ)*(2*π/7)-θ = -((θ/(2*π/7)-m)*(2*π/7)) := by field_simp; ring
    rw [e,abs_neg,abs_mul,abs_of_pos (by positivity : 0 < 2*π/7)]
    calc _ ≤ 1/2*(2*π/7) := mul_le_mul_of_nonneg_right r (by positivity)
      _ = _ := by ring
  refine ⟨n,by have := Int.emod_lt_of_pos m (by norm_num : (0:ℤ) < 7); rw [←hn] at this; exact_mod_cast this,?_,?_⟩
  · rw [val,←R]
    refine neg_le_neg (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [←cos_abs (_-θ)]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) small
  · rw [val,←R]
    exact neg_le_neg (mul_le_of_le_one_right (norm_nonneg _) (cos_le_one _))

/-! ### One step -/

theorem eta_cos : eta = 2*cos (2*π/7) := by
  have a := cosh_scale
  rw [Klein.Hexagonal.polygon] at a; linarith
theorem cos_seventh : cos (π/7)^2 = (2+eta)/4 := by
  have := cos_sq (π/7)
  rw [show 2*(π/7) = 2*π/7 by ring] at this
  rw [this,eta_cos]; ring

/-- The trace of the shortest elements. -/
def least : Int3 := ⟨-2,-3,-1⟩

/-- The deviations from the mean of the seven neighbours. -/
def lean (q : Quat) (n : ℕ) : ℝ := reach (spoke ⟨n % 7,Nat.mod_lt _ (by norm_num)⟩) q-(2*eta^2+6*eta+1)/7*reach pivot q

theorem lean_step (q : Quat) (n : ℕ) (h : n < 5) : lean q (n+2) = 2*cos (2*π/7)*lean q (n+1)-lean q n := by
  have s := spoke_step ⟨n,h⟩
  have k := congrArg (fun p => reach p q) s
  simp only [reach_add,reach_scale] at k
  have e : (⟨0,1,0⟩ : Int3).real = eta := by simp [Int3.real]
  rw [e] at k
  unfold lean
  simp only [Nat.mod_eq_of_lt (show n+2 < 7 by omega),Nat.mod_eq_of_lt (show n+1 < 7 by omega),Nat.mod_eq_of_lt (show n < 7 by omega),←eta_cos]
  have c : (2*eta^2+6*eta+1)/7*(2-eta) = eta := by linear_combination (-2/7)*Int3.root
  linear_combination k-reach pivot q*c

/-- The linear form in coordinates. -/
theorem reach_real (p q : Quat) : reach p q =
    2*(p.a.real*q.a.real-p.b.real*q.b.real-p.c.real*q.c.real-(eta^2+eta-1)*p.c.real*q.b.real-p.d.real*q.b.real-p.d.real*q.d.real)+
    (p.a.real*q.c.real+p.c.real*q.a.real-p.b.real*q.d.real+p.c.real*q.c.real-(eta^2+eta-1)*p.c.real*q.d.real+p.d.real*q.b.real)-
    (eta^2+eta-1)*(p.a.real*q.d.real+p.d.real*q.a.real+p.b.real*q.c.real-p.c.real*q.b.real+p.d.real*q.c.real-(eta^2+eta-1)*p.d.real*q.d.real) := by
  change ((Quat.mul p q).trace).real = _
  have t : T.real = eta^2+eta-1 := by simp [T,Int3.real]; ring
  simp only [Quat.mul,trace,Int3.real_add,Int3.real_mul,Int3.real_neg,t]; ring

theorem reach_pivot (q : Quat) : reach pivot q = -2*q.b.real+(-eta^2-eta+1)*q.c.real+(eta-2)*q.d.real := by
  rw [reach_real]
  generalize q.a.real = a; generalize q.b.real = b; generalize q.c.real = c; generalize q.d.real = d
  simp only [pivot,Int3.real]; push_cast
  linear_combination d*(eta+1)*Int3.root
theorem reach_zero (q : Quat) : reach (spoke 0) q = -2*q.b.real+(-eta^2-eta+1)*q.c.real-eta*q.d.real := by
  rw [reach_real]
  generalize q.a.real = a; generalize q.b.real = b; generalize q.c.real = c; generalize q.d.real = d
  simp only [spoke,Matrix.cons_val_zero,Int3.real]; push_cast
  linear_combination -d*(eta+1)*Int3.root
theorem reach_one (q : Quat) : reach (spoke 1) q = -2*eta*q.b.real+(eta^2-eta-3)*q.c.real-eta*q.d.real := by
  rw [reach_real]
  generalize q.a.real = a; generalize q.b.real = b; generalize q.c.real = c; generalize q.d.real = d
  simp only [spoke,Matrix.cons_val_one,Matrix.head_cons,Int3.real]; push_cast
  linear_combination (2*b*eta+2*b-2*c+d*eta+d)*Int3.root

theorem trace_real (q : Quat) : q.trace.real = 2*q.a.real+q.c.real-(eta^2+eta-1)*q.d.real := by
  have t : T.real = eta^2+eta-1 := by simp [T,Int3.real]; ring
  simp only [trace,Int3.real_add,Int3.real_mul,Int3.real_neg,t]; ring

/-- The size of the oscillation is determined by the trace and the distance. -/
theorem spread (q : Quat) (n : q.nrd = ⟨1,0,0⟩) : lean q 0^2+lean q 1^2-eta*lean q 0*lean q 1 =
    (eta^2+eta-2)*q.trace.real^2+(4*eta^2+5*eta-5)/7*reach pivot q^2-(4*eta^2+4*eta-8) := by
  have k := nrd_at root_eta q
  rw [n,show (⟨1,0,0⟩ : Int3).at eta = 1 by simp [Int3.at]] at k
  simp only [at_eta] at k
  have h0 : lean q 0 = reach (spoke 0) q-(2*eta^2+6*eta+1)/7*reach pivot q := rfl
  have h1 : lean q 1 = reach (spoke 1) q-(2*eta^2+6*eta+1)/7*reach pivot q := rfl
  rw [h0,h1,reach_zero,reach_one,reach_pivot,trace_real]
  have r := Int3.root
  generalize q.a.real = a at *; generalize q.b.real = b at *; generalize q.c.real = c at *; generalize q.d.real = d at *
  linear_combination (104*b^2/49 - 20*b*c/49 + 152*b*d/49 - 4*c^2*eta^6/49 - 261*c^2/49 + 8*c*d/49 + 146*d^2/49 + eta^5*(-20*c^2/49 + 8*c*d/49) + eta^4*(-16*b*c/49 - 8*c^2/49 + 16*c*d/49 - 4*d^2/49) + eta^3*(-36*b*c/49 + 16*b*d/49 + 72*c^2/49 - 44*c*d/49 - 45*d^2/49) + eta^2*(-16*b^2/49 + 72*b*c/49 - 12*b*d/49 + 113*c^2/49 - 32*c*d/49 - 82*d^2/49) + eta*(8*b^2/49 + 152*b*c/49 - 60*b*d/49 - 36*c^2/49 + 120*c*d/49 + 9*d^2/49))*r+(4*eta^2+4*eta-8)*k

theorem least_real : least.real^2 < 53.232 ∧ 53.229 < least.real^2 := by
  obtain ⟨l,u⟩ := eta_bounds
  norm_num at l u
  have e : least.real = -(2+3*eta+eta^2) := by simp [least,Int3.real]; ring
  have a : 7.29588 < 2+3*eta+eta^2 := by nlinarith
  have b : 2+3*eta+eta^2 < 7.29591 := by nlinarith
  rw [e]; constructor <;> nlinarith

/-- One of the neighbours is nearer to a distant axis. -/
theorem closer {q : Quat} (n : q.nrd = ⟨1,0,0⟩) (t : q.trace = least) (far : 3.5 < |reach pivot q|) :
    ∃ k, |reach pivot ((hop k).adj*q*hop k)| < |reach pivot q| := by
  suffices h : ∃ m < 7, |lean q m+(2*eta^2+6*eta+1)/7*reach pivot q| < |reach pivot q| by
    obtain ⟨m,hm,k⟩ := h
    refine ⟨⟨m % 7,Nat.mod_lt _ (by norm_num)⟩,?_⟩
    rw [←reach_hop]; unfold lean at k; rwa [sub_add_cancel] at k
  have sp := spread q n
  rw [t] at sp
  obtain ⟨l,u⟩ := eta_bounds
  norm_num at l u
  obtain ⟨t1,t2⟩ := least_real
  have pp := pi_pos
  have s0 : 0 < sin (2*π/7) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have s2 : sin (2*π/7)^2 = 1-eta^2/4 := by rw [sin_sq,eta_cos]; ring
  have c0 : 0 < cos (π/7) := cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  have c2 := cos_seventh
  set Y := reach pivot q
  set y := |Y|
  have yy : Y^2 = y^2 := (sq_abs Y).symm
  -- the oscillation, with the sign of the distance
  obtain ⟨σ,hσ,eσ⟩ : ∃ σ : ℝ, σ^2 = 1 ∧ Y = σ*y := by
    rcases le_total 0 Y with h|h
    · exact ⟨1,by norm_num,by rw [one_mul]; exact (abs_of_nonneg h).symm⟩
    · exact ⟨-1,by norm_num,by simp only [y,abs_of_nonpos h]; ring⟩
  let f : ℕ → ℝ := fun m => σ*lean q m
  have rec : ∀ m < 5, f (m+2) = 2*cos (2*π/7)*f (m+1)-f m := fun m hm => by
    simp only [f]; rw [lean_step q m hm]; ring
  let a := f 0
  let b := (f 1-f 0*cos (2*π/7))/sin (2*π/7)
  obtain ⟨m,hm,h1,h2⟩ := nearest a b
  rw [←wave s0.ne' rec m hm] at h1 h2
  set r := √(a^2+b^2)
  have r0 : 0 ≤ r := Real.sqrt_nonneg _
  have R : r^2*(1-eta^2/4) = (eta^2+eta-2)*least.real^2+(4*eta^2+5*eta-5)/7*y^2-(4*eta^2+4*eta-8) := by
    rw [←yy,←sp,Real.sq_sqrt (by positivity),←s2]
    have hb : b*sin (2*π/7) = f 1-f 0*cos (2*π/7) := div_mul_cancel₀ _ s0.ne'
    have e : (a^2+b^2)*sin (2*π/7)^2 = a^2*sin (2*π/7)^2+(b*sin (2*π/7))^2 := by ring
    rw [e,hb,sin_sq]
    simp only [a,f,eta_cos]
    linear_combination (lean q 0^2+lean q 1^2-2*cos (2*π/7)*lean q 0*lean q 1)*hσ
  refine ⟨m,hm,?_⟩
  have val : |lean q m+(2*eta^2+6*eta+1)/7*Y| = |f m+(2*eta^2+6*eta+1)/7*y| := by
    have : f m+(2*eta^2+6*eta+1)/7*y = σ*(lean q m+(2*eta^2+6*eta+1)/7*Y) := by
      simp only [f]; rw [eσ]; linear_combination -(2*eta^2+6*eta+1)/7*y*hσ
    have s1 : |σ| = 1 := by
      have : |σ|^2 = 1 := by rw [sq_abs,hσ]
      nlinarith [abs_nonneg σ]
    rw [this,abs_mul,s1,one_mul]
  rw [val]
  -- numerical bounds
  have e2a : 1.55495 < eta^2 := by nlinarith
  have e2b : eta^2 < 1.55497 := by nlinarith
  have C1 : 1.6559 < (2*eta^2+6*eta+1)/7 := by linarith
  have C2 : (2*eta^2+6*eta+1)/7 < 1.656 := by linarith
  generalize (2*eta^2+6*eta+1)/7 = C at *
  have B1 : 1.0649 < (4*eta^2+5*eta-5)/7 := by linarith
  have B2 : (4*eta^2+5*eta-5)/7 < 1.0651 := by linarith
  generalize (4*eta^2+5*eta-5)/7 = B at *
  have A1 : 39.47 < (eta^2+eta-2)*least.real^2-(4*eta^2+4*eta-8) := by nlinarith
  have A2 : (eta^2+eta-2)*least.real^2-(4*eta^2+4*eta-8) < 39.49 := by nlinarith
  have y2 : 12.25 < y^2 := by nlinarith
  have Ru : r^2 < ((C+1)*y)^2 := by
    have : r^2*0.6112 ≤ 39.49+1.0651*y^2 := by nlinarith [sq_nonneg r]
    have c : 7.053 ≤ (C+1)^2 := by nlinarith
    have := mul_le_mul_of_nonneg_right c (sq_nonneg y)
    rw [mul_pow]; linarith
  have Rl : ((C-1)*y)^2 < (r*cos (π/7))^2 := by
    have : 39.47+1.0649*y^2 ≤ r^2*0.6113 := by nlinarith [sq_nonneg r]
    have c : (C-1)^2 ≤ 0.4304 := by nlinarith
    have := mul_le_mul_of_nonneg_right c (sq_nonneg y)
    rw [mul_pow r,c2,mul_pow]
    have : r^2*0.8117 ≤ r^2*((2+eta)/4) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r)
    linarith
  have y0 : 0 < y := by linarith
  have g1 := lt_of_pow_lt_pow_left₀ 2 (by nlinarith) Ru
  have g2 := lt_of_pow_lt_pow_left₀ 2 (by positivity) Rl
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-! ### The end of the descent -/

theorem mat_inj {p q : Quat} (h : p.mat = q.mat) : p = q := by
  have := realSplit.injective h
  simp only [Quat.real,Prod.mk.injEq] at this
  exact Quat.ext (real_inj this.1) (real_inj this.2.1) (real_inj this.2.2.1) (real_inj this.2.2.2)

theorem conj_nrd {h q : Quat} (n : h.nrd = ⟨1,0,0⟩) (m : q.nrd = ⟨1,0,0⟩) : (h.adj*q*h).nrd = ⟨1,0,0⟩ := by
  rw [nrd_mul,nrd_mul,nrd_adj,n,m]; decide
theorem adj_mul_self {h : Quat} (n : h.nrd = ⟨1,0,0⟩) : h.adj*h = one ∧ h*h.adj = one := by
  have d : h.mat.det = 1 := by rw [mat_det,n]; simp [Int3.real]
  constructor <;> apply mat_inj <;> rw [mat_mul,adj_mat,mat_one]
  · rw [Matrix.adjugate_mul,d,one_smul]
  · rw [Matrix.mul_adjugate,d,one_smul]
theorem q_assoc (p q r : Quat) : p*q*r = p*(q*r) := mat_inj (by simp only [mat_mul,Matrix.mul_assoc])
theorem q_one (p : Quat) : p*one = p := mat_inj (by rw [mat_mul,mat_one,mul_one])
theorem one_q (p : Quat) : one*p = p := mat_inj (by rw [mat_mul,mat_one,one_mul])
theorem adj_mul (p q : Quat) : (p*q).adj = q.adj*p.adj := mat_inj (by
  rw [adj_mat,mat_mul,mat_mul,adj_mat,adj_mat,Matrix.adjugate_mul_distrib])
theorem adj_adj (p : Quat) : p.adj.adj = p := mat_inj (by
  rw [adj_mat,adj_mat,Matrix.adjugate_adjugate _ (by simp)]; simp)
theorem conj_trace {h : Quat} (n : h.nrd = ⟨1,0,0⟩) (q : Quat) : (h.adj*q*h).trace = q.trace := real_inj (by
  rw [←mat_trace,←mat_trace,mat_mul,Matrix.trace_mul_comm,←mat_mul,←q_assoc,(adj_mul_self n).2,one_q])

/-- The other conjugates of the distance are bounded. -/
theorem reach_at {e : ℝ} (he : Root e) (e1 : |e| ≤ 1.81) (s : (e^2+e-1)^2 ≤ 1.6) {p : Quat} (k : p.nrd = ⟨1,0,0⟩) :
    |(pivot*p).trace.at e| ≤ 40 := by
  obtain ⟨-,b1,c1,d1⟩ := unit_bound he s k
  have r : e^3 = 1+2*e-e^2 := he
  have f : (pivot*p).trace.at e = -2*p.b.at e+(-e^2-e+1)*p.c.at e+(e-2)*p.d.at e := by
    have g : (pivot*p).trace = (⟨-2,0,0⟩ : Int3)*p.b+(⟨1,-1,-1⟩ : Int3)*p.c+(⟨-2,1,0⟩ : Int3)*p.d := by
      apply real_inj
      have := reach_pivot p
      rw [reach] at this
      rw [this]; simp only [Int3.real_add,Int3.real_mul]; simp only [Int3.real]; push_cast; ring
    rw [g]; simp only [at_add,at_mul he]
    have x (a b c : ℤ) : (⟨a,b,c⟩ : Int3).at e = a+b*e+c*e^2 := rfl
    rw [x (-2) 0 0,x 1 (-1) (-1),x (-2) 1 0]; push_cast; ring
  rw [f]
  have s' : |-e^2-e+1| ≤ 1.3 := abs_le_of_sq_le_sq (by nlinarith) (by norm_num)
  have e2 : |e-2| ≤ 3.9 := (abs_sub _ _).trans (by norm_num; linarith)
  have m (x y X Y : ℝ) (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x*y| ≤ X*Y := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have m1 := m (-2) (p.b.at e) 2 1.7 (by norm_num) b1
  have m2 := m _ _ _ _ s' c1
  have m3 := m _ _ _ _ e2 d1
  refine (abs_add_three _ _ _).trans ?_
  norm_num at *; linarith

/-- The distances from the vertex to the conjugates of the axis which are not farther. -/
def distances (q : Quat) : Set Int3 :=
  {a | ∃ h : Quat, h.nrd = ⟨1,0,0⟩ ∧ a = (pivot*(h.adj*q*h)).trace ∧ |a.real| ≤ |reach pivot q|}
theorem distances_finite {q : Quat} (n : q.nrd = ⟨1,0,0⟩) : (distances q).Finite := by
  obtain ⟨u,v,ru,rv,hu,hv⟩ := conjugates
  refine (finite_box hu hv |reach pivot q| 40).subset ?_
  rintro a ⟨h,hn,e,b⟩
  have k := conj_nrd hn n
  have u2 : 0.198 < u^2 ∧ u^2 < 0.1982 := ⟨by nlinarith,by nlinarith⟩
  have v2 : 1.44 < v^2+v ∧ v^2+v < 1.446 := ⟨by nlinarith,by nlinarith⟩
  refine ⟨b,?_,?_⟩
  · rw [e]; exact reach_at ru (abs_le.mpr ⟨by linarith,by linarith⟩) (by nlinarith) k
  · rw [e]; exact reach_at rv (abs_le.mpr ⟨by linarith,by linarith⟩) (by nlinarith) k

/-- Every element of least trace has a conjugate whose axis is near the vertex. -/
theorem descend {q : Quat} (n : q.nrd = ⟨1,0,0⟩) (t : q.trace = least) :
    ∃ h : Quat, h.nrd = ⟨1,0,0⟩ ∧ |reach pivot (h.adj*q*h)| ≤ 3.5 := by
  have o : one.nrd = ⟨1,0,0⟩ := by decide
  have oa : one.adj = one := by decide
  have self : one.adj*q*one = q := by rw [q_one,oa,one_q]
  have ne : (distances q).Nonempty := ⟨(pivot*(one.adj*q*one)).trace,one,o,rfl,(congrArg (fun p => |reach pivot p|) self).le⟩
  obtain ⟨a,⟨h,hn,ea,b⟩,least'⟩ := Set.exists_min_image (distances q) (fun a => |a.real|) (distances_finite n) ne
  have ab : |a.real| = |reach pivot (h.adj*q*h)| := by rw [ea]; rfl
  refine ⟨h,hn,le_of_not_gt fun far => ?_⟩
  obtain ⟨k,hk⟩ := closer (conj_nrd hn n) ((conj_trace hn q).trans t) far
  have e : (hop k).adj*(h.adj*q*h)*hop k = (h*hop k).adj*q*(h*hop k) := by rw [adj_mul]; simp only [q_assoc]
  rw [e] at hk
  have hn' : (h*hop k).nrd = ⟨1,0,0⟩ := by rw [nrd_mul,hn,hop_norm]; decide
  have mem : (pivot*((h*hop k).adj*q*(h*hop k))).trace ∈ distances q := ⟨h*hop k,hn',rfl,(hk.le.trans ab.ge).trans b⟩
  have := least' _ mem
  have f : |a.real| ≤ |reach pivot ((h*hop k).adj*q*(h*hop k))| := this
  rw [ab] at f
  exact absurd hk (not_lt.mpr f)

#print axioms descend
end
end Klein.Order
