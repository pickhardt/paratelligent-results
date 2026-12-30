import NCensus

/-! # Classification of the shortest translations
Up to conjugation by the principal group and inversion there are exactly 21. -/
namespace Klein.Order
open Stability.Tiles.Triangulation
open Quat
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

theorem q_add_mul (p q r : Quat) : (p+q)*r = p*r+q*r := mat_inj (by simp only [mat_mul,mat_add,add_mul])
theorem q_mul_add (p q r : Quat) : p*(q+r) = p*q+p*r := mat_inj (by simp only [mat_mul,mat_add,mul_add])
theorem q_scale_mul (a : Int3) (p q : Quat) : scale a p*q = scale a (p*q) := mat_inj (by simp only [mat_mul,mat_scale,Matrix.smul_mul])
theorem q_mul_scale (a : Int3) (p q : Quat) : p*scale a q = scale a (p*q) := mat_inj (by simp only [mat_mul,mat_scale,Matrix.mul_smul])

/-- A unit is an element of the principal group times one of the coset representatives, up to sign. -/
theorem coset {H : Quat} (n : H.nrd = ⟨1,0,0⟩) : ∃ j m b, Level (H*back j m b) := by
  obtain ⟨r,k,e⟩ := digits_exists H
  have h : (digits r).nrd.res = 1 := by rw [←norm_shift _ k,←e,n]; decide
  obtain ⟨j,m,b,l⟩ := coset_table r h
  refine ⟨j,m,b,?_⟩
  rw [e,q_add_mul,q_scale_mul,level_shift]; exact l

def sgn (b : Bool) : Quat := if b then one else scale ⟨-1,0,0⟩ one
theorem sgn_conj (b : Bool) (p : Quat) : sgn b*p*(sgn b).adj = p := by
  cases b
  · apply mat_inj
    have a : (sgn false).adj = sgn false := by decide
    rw [a]; simp only [sgn,mat_mul,mat_scale,mat_one,Bool.false_eq_true,if_false]
    have : (⟨-1,0,0⟩ : Int3).real = -1 := by simp [Int3.real]
    rw [this]; simp
  · have a : (sgn true).adj = one := by decide
    rw [a,q_one]; exact one_q p
theorem back_norm (j m b) : (back j m b).nrd = ⟨1,0,0⟩ := by
  have : (sgn b).nrd = ⟨1,0,0⟩ := by cases b <;> decide
  change ((fixList m).adj*(turnList j).adj*sgn b).nrd = _
  rw [nrd_mul,nrd_mul,nrd_adj,nrd_adj,fix_norm,turn_norm,this]; decide

theorem conj_conj (p q r : Quat) : (p*q)*r*(p*q).adj = p*(q*r*q.adj)*p.adj := by rw [adj_mul]; simp only [q_assoc]

/-- Every shortest element of the principal group is conjugate in it to one of the 21 curves. -/
theorem classify {q : Quat} (n : q.nrd = ⟨1,0,0⟩) (t : q.trace = least) (l : Level q) :
    ∃ (δ : Quat) (j : Fin 21) (e : Bool), δ.nrd = ⟨1,0,0⟩ ∧ Level δ ∧ q = δ*curve j e*δ.adj := by
  obtain ⟨h,hn,near⟩ := descend n t
  obtain ⟨i,hi⟩ := near_table (conj_nrd hn n) ((conj_trace hn q).trans t) (level_conj hn l) near
  have q1 : q = h*shortest i*h.adj := by
    rw [←hi]
    calc q = (h*h.adj)*q*(h*h.adj) := by rw [(adj_mul_self hn).2,q_one,one_q]
      _ = _ := by simp only [q_assoc]
  rw [spin_table,←conj_conj] at q1
  have Hn : (h*spinList i).nrd = ⟨1,0,0⟩ := by rw [nrd_mul,hn,spin_norm]; decide
  generalize h*spinList i = H at *
  obtain ⟨j,m,b,lev⟩ := coset Hn
  refine ⟨H*back j m b,j,if fixSign m then spinSign i else !spinSign i,by rw [nrd_mul,Hn,back_norm]; decide,lev,?_⟩
  have c (e : Bool) : curve j e = turnList j*pick e*(turnList j).adj := rfl
  rw [c,←fix_table,←conj_conj,←conj_conj]
  have u : back j m b*(turnList j*fixList m) = sgn b := by
    have s (p : Quat) : sgn b*p = p*sgn b := by
      cases b <;> apply mat_inj <;> simp [sgn,mat_mul,mat_scale,mat_one]
    change (fixList m).adj*(turnList j).adj*sgn b*(turnList j*fixList m) = _
    rw [q_assoc _ (sgn b),s,←adj_mul,←q_assoc,(adj_mul_self (by rw [nrd_mul,turn_norm,fix_norm]; decide)).1,one_q]
  rw [show H*back j m b*turnList j*fixList m = H*(back j m b*(turnList j*fixList m)) by simp only [q_assoc],u,conj_conj,sgn_conj]
  exact q1

/-! ### The classes are different -/

/-- The residue of the difference from the identity. -/
def tone (q : Quat) : ZMod 7 × ZMod 7 × ZMod 7 × ZMod 7 := (q.a.mod,q.b.mod,q.c.mod,q.d.mod)
theorem lift_inj {r s : Quat} (h : lift r = lift s) : r = s := by
  have k := congrArg Quat.mat h
  simp only [lift,mat_add,mat_scale,add_right_inj] at k
  have ne : (⟨2,-1,0⟩ : Int3).real ≠ 0 := by
    have := eta_bounds; simp only [Int3.real]; norm_num at *; intro z; linarith
  exact mat_inj (smul_right_injective _ ne k)
theorem tone_shift (p k : Quat) : tone (p+scale ⟨2,-1,0⟩ k) = tone p :=
  Prod.ext (mod_shift _ _) (Prod.ext (mod_shift _ _) (Prod.ext (mod_shift _ _) (mod_shift _ _)))

theorem tone_conj {δ r s : Quat} (n : δ.nrd = ⟨1,0,0⟩) (l : Level δ) (e : lift s = δ*lift r*δ.adj) : tone s = tone r := by
  obtain ⟨k,hk⟩ := level_root l
  have a : δ*lift r*δ.adj = lift (δ*r*δ.adj) := by
    simp only [lift,q_mul_add,q_add_mul,q_one,q_mul_scale,q_scale_mul,(adj_mul_self n).2]
  rw [a] at e
  rw [lift_inj e]
  have la : ∃ k', δ.adj = lift k' := ⟨k.adj,by
    rw [hk]; apply mat_inj
    rw [adj_mat]; simp only [lift,mat_add,mat_one,mat_scale,adj_mat]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]⟩
  obtain ⟨k',hk'⟩ := la
  have : δ*r*δ.adj = r+scale ⟨2,-1,0⟩ (k*r+r*k'+scale ⟨2,-1,0⟩ (k*r*k')) := by
    rw [hk',hk]; apply mat_inj
    simp only [lift,mat_mul,mat_add,mat_one,mat_scale,add_mul,mul_add,one_mul,mul_one,Matrix.smul_mul,Matrix.mul_smul,smul_add]
    abel
  rw [this,tone_shift]

theorem root_table : ∀ j, curve j true = lift (rootList j) := by decide +kernel
/-- The root of the inverse. -/
def flipRoot (r : Quat) : Quat := r.adj
theorem flip_table : ∀ j, curve j false = lift (flipRoot (rootList j)) := by decide +kernel
theorem curve_norm : ∀ j e, (curve j e).nrd = ⟨1,0,0⟩ := by decide +kernel
theorem curve_trace : ∀ j e, (curve j e).trace = least := by decide +kernel
def rootOf (j : Fin 21) (e : Bool) : Quat := if e then rootList j else flipRoot (rootList j)
theorem curve_lift (j e) : curve j e = lift (rootOf j e) := by cases e; exact flip_table j; exact root_table j
theorem tones : ∀ j k e f, tone (rootOf j e) = tone (rootOf k f) → j = k := by decide +kernel

/-- Conjugate curves are equal. -/
theorem distinct {δ : Quat} {j k e f} (n : δ.nrd = ⟨1,0,0⟩) (l : Level δ) (h : curve j e = δ*curve k f*δ.adj) : j = k := by
  rw [curve_lift,curve_lift] at h
  exact tones j k e f (tone_conj n l h)
theorem curve_level (j e) : Level (curve j e) := by rw [curve_lift]; exact level_lift _

#print axioms classify
#print axioms distinct
end
end Klein.Order
