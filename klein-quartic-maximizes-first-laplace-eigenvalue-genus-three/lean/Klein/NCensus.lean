import NDescent

/-! # The 21 classes of shortest translations
An element of the principal group of least trace has a conjugate among 14 explicit ones.
The cosets of the principal group in the units of norm one are counted modulo `2-η`, and leave 21
classes up to inversion. These are different, because the residue of `(γ-1)/(2-η)` is invariant. -/
namespace Klein.Order
open Stability.Tiles.Triangulation
open Hurwitz (eta)
open Quat Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 60000

def unitCurve : Quat := ⟨⟨-2,-5,-2⟩,⟨-2,-7,-3⟩,⟨2,7,3⟩,⟨0,0,0⟩⟩
def turnList : Fin 21 → Quat := ![⟨⟨1,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1,0,0⟩⟩,
  ⟨⟨-1,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1,-1,-1⟩⟩,
  ⟨⟨-1,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1,1,0⟩⟩,
  ⟨⟨-1,-1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1,-1,0⟩⟩,
  ⟨⟨1,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1,1,1⟩⟩,
  ⟨⟨1,-1,-1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1,0,0⟩⟩,
  ⟨⟨0,0,0⟩,⟨0,0,0⟩,⟨-1,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨0,0,0⟩,⟨-1,0,0⟩,⟨-1,1,1⟩,⟨0,0,0⟩⟩,
  ⟨⟨0,0,0⟩,⟨-1,1,1⟩,⟨-1,-1,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨1,0,0⟩,⟨0,0,0⟩,⟨-1,0,0⟩,⟨-1,1,1⟩⟩,
  ⟨⟨1,-1,-1⟩,⟨-1,0,0⟩,⟨-1,1,1⟩,⟨-1,-1,0⟩⟩,
  ⟨⟨1,-1,-1⟩,⟨1,0,0⟩,⟨0,0,0⟩,⟨-2,-1,0⟩⟩,
  ⟨⟨2,1,0⟩,⟨0,0,0⟩,⟨-1,0,0⟩,⟨0,2,1⟩⟩,
  ⟨⟨1,1,0⟩,⟨1,-1,-1⟩,⟨1,0,0⟩,⟨0,2,1⟩⟩,
  ⟨⟨0,-2,-1⟩,⟨1,0,0⟩,⟨0,0,0⟩,⟨-1,-2,-1⟩⟩,
  ⟨⟨-1,-1,0⟩,⟨1,1,0⟩,⟨1,-1,-1⟩,⟨0,-2,-1⟩⟩,
  ⟨⟨0,2,1⟩,⟨1,-1,-1⟩,⟨1,0,0⟩,⟨1,2,1⟩⟩,
  ⟨⟨-1,1,1⟩,⟨-1,-1,0⟩,⟨1,1,0⟩,⟨2,1,0⟩⟩,
  ⟨⟨-2,-1,0⟩,⟨1,1,0⟩,⟨1,-1,-1⟩,⟨0,-2,-1⟩⟩,
  ⟨⟨-1,0,0⟩,⟨-1,1,1⟩,⟨-1,-1,0⟩,⟨1,-1,-1⟩⟩]
def fixList : Fin 8 → Quat := ![⟨⟨1,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨0,0,0⟩,⟨-1,-1,0⟩,⟨1,1,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨-1,1,1⟩,⟨1,1,0⟩,⟨1,-1,-1⟩,⟨1,0,0⟩⟩,
  ⟨⟨0,2,1⟩,⟨-1,1,1⟩,⟨-1,-1,0⟩,⟨2,1,0⟩⟩,
  ⟨⟨-1,-1,0⟩,⟨-1,-1,0⟩,⟨1,1,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨0,0,0⟩,⟨2,1,0⟩,⟨1,-1,-1⟩,⟨-1,0,0⟩⟩,
  ⟨⟨2,3,1⟩,⟨-1,1,1⟩,⟨-2,-1,0⟩,⟨1,3,1⟩⟩,
  ⟨⟨-1,0,0⟩,⟨-1,-2,-1⟩,⟨1,2,1⟩,⟨0,0,0⟩⟩]
def fixSign : Fin 8 → Bool := ![true,true,false,false,true,false,false,true]
def spinList : Fin 14 → Quat := ![⟨⟨1,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨1,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1,1,1⟩⟩,
  ⟨⟨1,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1,1,1⟩⟩,
  ⟨⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1,0,0⟩⟩,
  ⟨⟨1,-1,-1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1,0,0⟩⟩,
  ⟨⟨1,-1,-1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1,0,0⟩⟩,
  ⟨⟨-1,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1,1,0⟩⟩,
  ⟨⟨-1,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1,-1,-1⟩⟩,
  ⟨⟨-1,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1,-1,-1⟩⟩,
  ⟨⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1,0,0⟩⟩,
  ⟨⟨1,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨-1,-1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1,-1,0⟩⟩,
  ⟨⟨-1,-1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨-1,-1,0⟩⟩,
  ⟨⟨-1,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨1,1,0⟩⟩]
def spinSign : Fin 14 → Bool := ![true,false,true,true,true,false,false,false,true,false,false,false,true,true]
def shortest : Fin 14 → Quat := ![⟨⟨-2,-5,-2⟩,⟨-2,-7,-3⟩,⟨2,7,3⟩,⟨0,0,0⟩⟩,
  ⟨⟨-2,-8,-4⟩,⟨0,0,0⟩,⟨0,3,2⟩,⟨-3,-5,-2⟩⟩,
  ⟨⟨0,5,3⟩,⟨0,0,0⟩,⟨0,-3,-2⟩,⟨3,5,2⟩⟩,
  ⟨⟨-5,-10,-4⟩,⟨0,-3,-2⟩,⟨3,5,2⟩,⟨-2,-7,-3⟩⟩,
  ⟨⟨0,2,1⟩,⟨-3,-5,-2⟩,⟨0,3,2⟩,⟨3,5,2⟩⟩,
  ⟨⟨-2,-5,-2⟩,⟨3,5,2⟩,⟨0,-3,-2⟩,⟨-3,-5,-2⟩⟩,
  ⟨⟨0,2,1⟩,⟨-2,-7,-3⟩,⟨3,5,2⟩,⟨2,7,3⟩⟩,
  ⟨⟨3,7,3⟩,⟨0,-3,-2⟩,⟨0,0,0⟩,⟨2,10,5⟩⟩,
  ⟨⟨-5,-10,-4⟩,⟨0,3,2⟩,⟨0,0,0⟩,⟨-2,-10,-5⟩⟩,
  ⟨⟨3,7,3⟩,⟨0,3,2⟩,⟨-3,-5,-2⟩,⟨2,7,3⟩⟩,
  ⟨⟨0,2,1⟩,⟨2,7,3⟩,⟨-2,-7,-3⟩,⟨0,0,0⟩⟩,
  ⟨⟨-2,-5,-2⟩,⟨-3,-5,-2⟩,⟨2,7,3⟩,⟨0,0,0⟩⟩,
  ⟨⟨0,2,1⟩,⟨3,5,2⟩,⟨-2,-7,-3⟩,⟨0,0,0⟩⟩,
  ⟨⟨-2,-5,-2⟩,⟨2,7,3⟩,⟨-3,-5,-2⟩,⟨-2,-7,-3⟩⟩]
def rootList : Fin 21 → Quat := ![⟨⟨-3,-7,-3⟩,⟨-3,-9,-4⟩,⟨3,9,4⟩,⟨0,0,0⟩⟩,
  ⟨⟨-6,-14,-6⟩,⟨-1,-4,-2⟩,⟨3,7,3⟩,⟨-3,-9,-4⟩⟩,
  ⟨⟨-6,-14,-6⟩,⟨1,4,2⟩,⟨0,0,0⟩,⟨-4,-13,-6⟩⟩,
  ⟨⟨-3,-7,-3⟩,⟨3,9,4⟩,⟨-3,-7,-3⟩,⟨-3,-9,-4⟩⟩,
  ⟨⟨0,2,1⟩,⟨3,7,3⟩,⟨-3,-9,-4⟩,⟨0,0,0⟩⟩,
  ⟨⟨1,6,3⟩,⟨0,0,0⟩,⟨-1,-4,-2⟩,⟨3,7,3⟩⟩,
  ⟨⟨0,2,1⟩,⟨-3,-7,-3⟩,⟨1,4,2⟩,⟨3,7,3⟩⟩,
  ⟨⟨3,9,4⟩,⟨0,0,0⟩,⟨-3,-7,-3⟩,⟨3,9,4⟩⟩,
  ⟨⟨3,9,4⟩,⟨-3,-9,-4⟩,⟨0,0,0⟩,⟨4,13,6⟩⟩,
  ⟨⟨0,2,1⟩,⟨-4,-13,-6⟩,⟨3,7,3⟩,⟨3,9,4⟩⟩,
  ⟨⟨-3,-7,-3⟩,⟨-7,-20,-9⟩,⟨6,16,7⟩,⟨1,4,2⟩⟩,
  ⟨⟨-6,-14,-6⟩,⟨-6,-16,-7⟩,⟨6,16,7⟩,⟨-1,-4,-2⟩⟩,
  ⟨⟨-10,-27,-12⟩,⟨-6,-16,-7⟩,⟨7,20,9⟩,⟨-6,-16,-7⟩⟩,
  ⟨⟨-10,-27,-12⟩,⟨-3,-7,-3⟩,⟨4,13,6⟩,⟨-7,-20,-9⟩⟩,
  ⟨⟨-13,-36,-16⟩,⟨0,0,0⟩,⟨3,9,4⟩,⟨-12,-32,-14⟩⟩,
  ⟨⟨-10,-27,-12⟩,⟨3,7,3⟩,⟨0,0,0⟩,⟨-10,-27,-12⟩⟩,
  ⟨⟨-10,-27,-12⟩,⟨6,16,7⟩,⟨-3,-9,-4⟩,⟨-12,-32,-14⟩⟩,
  ⟨⟨-6,-14,-6⟩,⟨6,16,7⟩,⟨-4,-13,-6⟩,⟨-7,-20,-9⟩⟩,
  ⟨⟨-3,-7,-3⟩,⟨7,20,9⟩,⟨-7,-20,-9⟩,⟨-6,-16,-7⟩⟩,
  ⟨⟨0,2,1⟩,⟨4,13,6⟩,⟨-6,-16,-7⟩,⟨-1,-4,-2⟩⟩,
  ⟨⟨3,9,4⟩,⟨3,9,4⟩,⟨-6,-16,-7⟩,⟨1,4,2⟩⟩]

/-! ### Residues modulo `2-η` -/

/-- The residue in the field of seven elements. -/
def Int3.res (a : Int3) : ℤ := (a.x+2*a.y+4*a.z) % 7
/-- Congruent to one. -/
def Level (q : Quat) : Prop := q.a.res = 1 ∧ q.b.res = 0 ∧ q.c.res = 0 ∧ q.d.res = 0
instance (q : Quat) : Decidable (Level q) := by unfold Level; infer_instance

theorem res_scale (a : Int3) : ((⟨2,-1,0⟩ : Int3)*a).res = 0 := by
  change (Int3.mul ⟨2,-1,0⟩ a).res = 0
  simp only [Int3.mul,Int3.res]; omega
theorem res_add (a b : Int3) : (a+b).res = (a.res+b.res) % 7 := by
  change (Int3.add a b).res = _
  simp only [Int3.add,Int3.res]; omega
theorem res_divide {a : Int3} (h : a.res = 0) : ∃ b, a = (⟨2,-1,0⟩ : Int3)*b := by
  obtain ⟨x,y,z⟩ := a
  simp only [Int3.res] at h
  obtain ⟨k,hk⟩ := Int.dvd_of_emod_eq_zero h
  refine ⟨⟨4*k-y-2*z,3*k-z,k⟩,?_⟩
  change _ = Int3.mul _ _
  simp only [Int3.mul,Int3.mk.injEq]; omega

theorem level_lift (r : Quat) : Level (lift r) := by
  have h (a : Int3) (n : ℤ) (hn : n % 7 = n) (hs : (⟨n,0,0⟩ : Int3).res = n) : ((⟨n,0,0⟩ : Int3)+(⟨2,-1,0⟩ : Int3)*a).res = n := by
    rw [res_add,res_scale,hs,add_zero,hn]
  exact ⟨h _ 1 (by norm_num) (by decide),h _ 0 (by norm_num) (by decide),h _ 0 (by norm_num) (by decide),h _ 0 (by norm_num) (by decide)⟩
theorem level_root {q : Quat} (h : Level q) : ∃ r, q = lift r := by
  obtain ⟨ha,hb,hc,hd⟩ := h
  have ha' : (q.a+(⟨-1,0,0⟩ : Int3)).res = 0 := by rw [res_add,ha]; decide
  obtain ⟨a,ea⟩ := res_divide ha'
  obtain ⟨b,eb⟩ := res_divide hb
  obtain ⟨c,ec⟩ := res_divide hc
  obtain ⟨d,ed⟩ := res_divide hd
  refine ⟨⟨a,b,c,d⟩,mat_inj ?_⟩
  rw [lift,mat_add,mat_one,mat_scale]
  have e (x y : Int3) (h : x = (⟨2,-1,0⟩ : Int3)*y) : x.real = (⟨2,-1,0⟩ : Int3).real*y.real := by rw [h,Int3.real_mul]
  have ea := e _ _ ea; rw [Int3.real_add,show (⟨-1,0,0⟩ : Int3).real = -1 by simp [Int3.real]] at ea
  have k : q.real = (1,0,0,0)+(⟨2,-1,0⟩ : Int3).real • (⟨a,b,c,d⟩ : Quat).real := by
    simp only [Quat.real]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · change q.a.real = 1+_*a.real; linarith
    · change q.b.real = 0+_*b.real; rw [zero_add]; exact e _ _ eb
    · change q.c.real = 0+_*c.real; rw [zero_add]; exact e _ _ ec
    · change q.d.real = 0+_*d.real; rw [zero_add]; exact e _ _ ed
  rw [Quat.mat,k,map_add,map_smul,realSplit_one]; rfl

/-- The principal group is normal. -/
theorem level_conj {h q : Quat} (n : h.nrd = ⟨1,0,0⟩) (l : Level q) : Level (h.adj*q*h) := by
  obtain ⟨r,rfl⟩ := level_root l
  have e : h.adj*lift r*h = lift (h.adj*r*h) := mat_inj (by
    have k := congrArg Quat.mat (adj_mul_self n).1
    rw [mat_mul,mat_one] at k
    simp only [lift,mat_mul,mat_add,mat_one,mat_scale,mul_add,add_mul,mul_one,Matrix.mul_smul,Matrix.smul_mul,k])
  rw [e]; exact level_lift _

/-! ### The finite search -/

def small (a : Int3) : Bool := |a.x*10000+a.y*12470+a.z*15550| ≤ 420060 && |a.x*10000-4450*a.y+1981*a.z| ≤ 17060 &&
  |a.x*10000-18019*a.y+32470*a.z| ≤ 17060
def table0 : List Int3 := [⟨-5,-15,-7⟩,⟨-5,-12,-5⟩,⟨-5,-9,-3⟩,⟨-3,-8,-4⟩,⟨-3,-5,-2⟩,⟨-2,-10,-5⟩,⟨-2,-7,-3⟩,⟨-1,2,1⟩,⟨0,-3,-2⟩,⟨0,0,0⟩,⟨0,3,2⟩,⟨1,-2,-1⟩,⟨2,7,3⟩,⟨2,10,5⟩,⟨3,5,2⟩,⟨3,8,4⟩,⟨5,9,3⟩,⟨5,12,5⟩,⟨5,15,7⟩]
def table1 : List Int3 := [⟨-7,-17,-7⟩,⟨-5,-13,-6⟩,⟨-5,-10,-4⟩,⟨-4,-15,-7⟩,⟨-4,-12,-5⟩,⟨-2,-8,-4⟩,⟨-2,-5,-2⟩,⟨-2,-2,0⟩,⟨0,-1,-1⟩,⟨0,2,1⟩,⟨0,5,3⟩,⟨1,0,0⟩,⟨2,9,4⟩,⟨3,4,1⟩,⟨3,7,3⟩,⟨3,10,5⟩,⟨5,14,6⟩,⟨5,17,8⟩,⟨6,12,5⟩,⟨6,15,7⟩]
theorem small_flat : ∀ z ∈ Finset.Icc (-10:ℤ) 10, ∀ y ∈ Finset.Icc (-25:ℤ) 25, |13569*y-30489*z| ≤ 34120 → ∀ x ∈ Finset.Icc (-15:ℤ) 15,
    small ⟨x,y,z⟩ = true → ((⟨x,y,z⟩ : Int3).res = 0 → ⟨x,y,z⟩ ∈ table0) ∧ ((⟨x,y,z⟩ : Int3).res = 1 → ⟨x,y,z⟩ ∈ table1) := by
  decide +kernel
theorem small_table : ∀ x ∈ Finset.Icc (-15:ℤ) 15, ∀ y ∈ Finset.Icc (-25:ℤ) 25, ∀ z ∈ Finset.Icc (-10:ℤ) 10,
    small ⟨x,y,z⟩ = true → ((⟨x,y,z⟩ : Int3).res = 0 → ⟨x,y,z⟩ ∈ table0) ∧ ((⟨x,y,z⟩ : Int3).res = 1 → ⟨x,y,z⟩ ∈ table1) := by
  intro x hx y hy z hz s
  refine small_flat z hz y hy ?_ x hx s
  simp only [small,Bool.and_eq_true,decide_eq_true_eq,abs_le] at s
  exact abs_le.mpr ⟨by omega,by omega⟩
/-- Greater than 3.5. -/
def distant (u : Int3) : Bool := 0 < (u+u+⟨-7,0,0⟩).low || 0 < (-(u+u)+⟨-7,0,0⟩).low
/-- The trace does not involve the second coordinate. -/
def flat (a c d : Int3) : Int3 := a+a+c+ -(Quat.T*d)
theorem search_flat : ∀ a ∈ table1, ∀ c ∈ table0, ∀ d ∈ table0, flat a c d = least → ∀ b ∈ table0,
    (⟨a,b,c,d⟩ : Quat).nrd = ⟨1,0,0⟩ → (∃ i, (⟨a,b,c,d⟩ : Quat) = shortest i) ∨ distant (pivot*(⟨a,b,c,d⟩ : Quat)).trace = true := by
  decide +kernel
theorem search : ∀ a ∈ table1, ∀ b ∈ table0, ∀ c ∈ table0, ∀ d ∈ table0, (⟨a,b,c,d⟩ : Quat).trace = least →
    (⟨a,b,c,d⟩ : Quat).nrd = ⟨1,0,0⟩ → (∃ i, (⟨a,b,c,d⟩ : Quat) = shortest i) ∨ distant (pivot*(⟨a,b,c,d⟩ : Quat)).trace = true :=
  fun a ha b hb c hc d hd t => search_flat a ha c hc d hd t b hb

theorem small_of {a : Int3} {u v : ℝ} (hu : -0.4451 < u ∧ u < -0.445) (hv : -1.802 < v ∧ v < -1.8019)
    (h1 : |a.at eta| ≤ 42) (h2 : |a.at u| ≤ 1.7) (h3 : |a.at v| ≤ 1.7) :
    (a.res = 0 → a ∈ table0) ∧ (a.res = 1 → a ∈ table1) := by
  obtain ⟨bx,by',bz⟩ := coordinate_box hu hv h1 h2 h3
  have cut (n N : ℤ) (h : |(n:ℝ)| < N+1) : n ∈ Finset.Icc (-N) N := by
    rw [abs_lt] at h
    have h1 : -(N+1) < n := by exact_mod_cast (by push_cast; linarith [h.1] : ((-(N+1) : ℤ):ℝ) < n)
    have h2 : n < N+1 := by exact_mod_cast h.2
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  obtain ⟨x,y,z⟩ := a
  refine small_table x (cut _ 15 (by push_cast; norm_num at *; linarith)) y (cut _ 25 (by push_cast; norm_num at *; linarith))
    z (cut _ 10 (by push_cast; norm_num at *; linarith)) ?_
  obtain ⟨l,m⟩ := eta_bounds
  norm_num at l m
  simp only [Int3.at] at h1 h2 h3 bx by' bz
  have yb : |(y:ℝ)| ≤ 25 := by norm_num at *; linarith
  have zb : |(z:ℝ)| ≤ 10 := by norm_num at *; linarith
  have err (p q : ℝ) (r s c t w : ℝ) (hr : |r-p| ≤ s) (hs : |t-q| ≤ w) (ht : |(x:ℝ)+y*p+z*q| ≤ c) (sw : 25*s+10*w ≤ 0.006) :
      |(x:ℝ)+y*r+z*t| ≤ c+0.006 := by
    have e : (x:ℝ)+y*r+z*t = ((x:ℝ)+y*p+z*q)+(y*(r-p)+z*(t-q)) := by ring
    rw [e]
    refine (abs_add _ _).trans (add_le_add ht ((abs_add _ _).trans ?_))
    rw [abs_mul,abs_mul]
    have a1 := mul_le_mul yb hr (abs_nonneg _) (by norm_num)
    have a2 := mul_le_mul zb hs (abs_nonneg _) (by norm_num)
    linarith
  have e1 := err eta (eta^2) 1.247 0.00003 42 1.555 0.00005 (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by nlinarith,by nlinarith⟩) h1 (by norm_num)
  have e2 := err u (u^2) (-0.445) 0.0001 1.7 0.1981 0.0001 (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by nlinarith,by nlinarith⟩) h2 (by norm_num)
  have e3 := err v (v^2) (-1.8019) 0.0001 1.7 3.247 0.0003 (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by nlinarith,by nlinarith⟩) h3 (by norm_num)
  have fin (r : ℝ) (n C : ℤ) (hr : (n:ℝ) = 10000*r) (h : |r| ≤ C/10000) : |n| ≤ C := by
    have : |(n:ℝ)| ≤ C := by rw [hr,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 10000)]; linarith
    exact_mod_cast this
  simp only [small,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨fin (x+y*1.247+z*1.555) _ 420060 (by push_cast; ring) (e1.trans (by norm_num)),
    fin (x+y*(-0.445)+z*0.1981) _ 17060 (by push_cast; ring) (e2.trans (by norm_num))⟩,
    fin (x+y*(-1.8019)+z*3.247) _ 17060 (by push_cast; ring) (e3.trans (by norm_num))⟩

/-- The coordinates of an element near the vertex. -/
theorem coordinates_le {q : Quat} (n : q.nrd = ⟨1,0,0⟩) (t : q.trace = least) (near : |reach pivot q| ≤ 3.5) :
    |q.a.real| ≤ 42 ∧ |q.b.real| ≤ 42 ∧ |q.c.real| ≤ 42 ∧ |q.d.real| ≤ 42 := by
  have sp := spread q n
  have tr := congrArg Int3.real t
  rw [t] at sp
  obtain ⟨l,m⟩ := eta_bounds
  norm_num at l m
  obtain ⟨t1,t2⟩ := least_real
  have e2a : 1.55495 < eta^2 := by nlinarith
  have e2b : eta^2 < 1.55497 := by nlinarith
  have lr : least.real = -(2+3*eta+eta^2) := by simp [least,Int3.real]; ring
  rw [trace_real,lr] at tr
  have y2 : reach pivot q^2 ≤ 12.25 := by have := sq_le_sq' (abs_le.mp near).1 (abs_le.mp near).2; norm_num at this ⊢; exact this
  have h0 : lean q 0 = reach (spoke 0) q-(2*eta^2+6*eta+1)/7*reach pivot q := rfl
  have h1 : lean q 1 = reach (spoke 1) q-(2*eta^2+6*eta+1)/7*reach pivot q := rfl
  have C1 : 1.6559 < (2*eta^2+6*eta+1)/7 := by linarith
  have C2 : (2*eta^2+6*eta+1)/7 < 1.656 := by linarith
  have hC : (2*eta^2+6*eta+1)/7*(2-eta) = eta := by linear_combination (-2/7)*Int3.root
  generalize (2*eta^2+6*eta+1)/7 = C at *
  have B2 : (4*eta^2+5*eta-5)/7 < 1.0651 := by linarith
  generalize (4*eta^2+5*eta-5)/7 = B at *
  have A2 : (eta^2+eta-2)*least.real^2-(4*eta^2+4*eta-8) < 39.49 := by nlinarith
  have tot : lean q 0^2+lean q 1^2-eta*lean q 0*lean q 1 ≤ 52.6 := by nlinarith [sq_nonneg (reach pivot q)]
  have w0 : |lean q 0| ≤ 9.3 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (lean q 1-eta/2*lean q 0),sq_nonneg (lean q 0)]) (by norm_num)
  have w1 : |lean q 1| ≤ 9.3 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (lean q 0-eta/2*lean q 1),sq_nonneg (lean q 1)]) (by norm_num)
  have r := Int3.root
  have ep := reach_pivot q; have e0 := reach_zero q; have e1 := reach_one q
  rw [e0] at h0; rw [e1] at h1
  rw [abs_le] at w0 w1 near
  generalize reach pivot q = Y at *
  generalize lean q 0 = L at *; generalize lean q 1 = M at *
  generalize q.a.real = a at *; generalize q.b.real = b at *; generalize q.c.real = c at *; generalize q.d.real = d at *
  have hd : d*(2*eta-2) = Y-L-C*Y := by linear_combination h0-ep
  have hc : c*(eta^2-2) = M-eta/2*L := by linear_combination (-1)*h1+eta/2*h0+eta/2*ep+Y/2*hC-c*r
  have hb : b = -L/2+(eta^2/2+eta)*M := by
    linear_combination (1/2)*h0-(eta^2/2+eta)*h1+(eta+1)^2/2*ep+Y/2*(eta^2+2*eta)*hC+(b-c*eta-c+d+Y/2*(C+1))*r
  obtain ⟨n1,n2⟩ := near; obtain ⟨l1,l2⟩ := w0; obtain ⟨m1,m2⟩ := w1
  have CY : -5.8 ≤ C*Y ∧ C*Y ≤ 5.8 := ⟨by nlinarith,by nlinarith⟩
  have K : -2.3 ≤ Y-C*Y ∧ Y-C*Y ≤ 2.3 := ⟨by nlinarith,by nlinarith⟩
  have E1 : -5.8 ≤ eta/2*L ∧ eta/2*L ≤ 5.8 := ⟨by nlinarith,by nlinarith⟩
  have d1 : |d| ≤ 23.5 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have c1 : |c| ≤ 34 := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  have S1 : 2.02 ≤ eta^2/2+eta ∧ eta^2/2+eta ≤ 2.03 := ⟨by linarith,by linarith⟩
  have b1 : |b| ≤ 24 := by rw [hb]; exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  refine ⟨?_,b1.trans (by norm_num),c1.trans (by norm_num),d1.trans (by norm_num)⟩
  have T1 : 1.8019 ≤ eta^2+eta-1 ∧ eta^2+eta-1 ≤ 1.802 := ⟨by linarith,by linarith⟩
  rw [abs_le] at d1 c1 ⊢
  obtain ⟨d1,d2⟩ := d1; obtain ⟨c1,c2⟩ := c1
  have D : -42.347 ≤ (eta^2+eta-1)*d ∧ (eta^2+eta-1)*d ≤ 42.347 := ⟨by nlinarith,by nlinarith⟩
  constructor <;> linarith

/-- An element of the principal group of least trace near the vertex is one of the 14. -/
theorem near_table {q : Quat} (n : q.nrd = ⟨1,0,0⟩) (t : q.trace = least) (l : Level q) (near : |reach pivot q| ≤ 3.5) :
    ∃ i, q = shortest i := by
  obtain ⟨u,v,ru,rv,hu,hv⟩ := conjugates
  have u2 : 0.198 < u^2 ∧ u^2 < 0.1982 := ⟨by nlinarith,by nlinarith⟩
  have v2 : 1.44 < v^2+v ∧ v^2+v < 1.446 := ⟨by nlinarith,by nlinarith⟩
  obtain ⟨a1,b1,c1,d1⟩ := coordinates_le n t near
  obtain ⟨a2,b2,c2,d2⟩ := unit_bound ru (by nlinarith) n
  obtain ⟨a3,b3,c3,d3⟩ := unit_bound rv (by nlinarith) n
  rcases search _ ((small_of hu hv a1 a2 a3).2 l.1) _ ((small_of hu hv b1 b2 b3).1 l.2.1) _ ((small_of hu hv c1 c2 c3).1 l.2.2.1)
    _ ((small_of hu hv d1 d2 d3).1 l.2.2.2) t n with h|h
  · exact h
  · exfalso
    change distant (pivot*q).trace = true at h
    have seven : (⟨-7,0,0⟩ : Int3).real = -7 := by simp [Int3.real]
    obtain ⟨n1,n2⟩ := abs_le.mp near
    rw [reach] at n1 n2
    simp only [distant,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with h|h <;> have := Int3.pos h <;> simp only [Int3.real_add,Int3.real_neg,seven] at this <;> linarith

/-! ### Cosets of the principal group -/

/-- The 21 curves, in both directions. -/
def curve (j : Fin 21) (e : Bool) : Quat := turnList j*(if e then unitCurve else unitCurve.adj)*(turnList j).adj
theorem turn_norm : ∀ j, (turnList j).nrd = ⟨1,0,0⟩ := by decide +kernel
theorem fix_norm : ∀ j, (fixList j).nrd = ⟨1,0,0⟩ := by decide +kernel
theorem spin_norm : ∀ j, (spinList j).nrd = ⟨1,0,0⟩ := by decide +kernel
def pick (e : Bool) : Quat := if e then unitCurve else unitCurve.adj
theorem spin_table : ∀ i, shortest i = spinList i*pick (spinSign i)*(spinList i).adj := by decide +kernel
theorem fix_table : ∀ m e, fixList m*pick e*(fixList m).adj = pick (if fixSign m then e else !e) := by decide +kernel

/-- The quaternion with the residues as coordinates. -/
def digit (x : Fin 7) : Int3 := ⟨x.val,0,0⟩
def digits (r : Fin 7 × Fin 7 × Fin 7 × Fin 7) : Quat := ⟨digit r.1,digit r.2.1,digit r.2.2.1,digit r.2.2.2⟩
def back (j : Fin 21) (m : Fin 8) (b : Bool) : Quat := (fixList m).adj*(turnList j).adj*(if b then one else scale ⟨-1,0,0⟩ one)
def backs : List (Quat × Fin 21 × Fin 8 × Bool) := (List.finRange 21).flatMap fun j => (List.finRange 8).flatMap fun m =>
  [(back j m true,j,m,true),(back j m false,j,m,false)]
theorem digit_exists (a : Int3) : ∃ x b, a = digit x+(⟨2,-1,0⟩ : Int3)*b := by
  have h0 : 0 ≤ a.res := Int.emod_nonneg _ (by norm_num)
  have h7 : a.res < 7 := Int.emod_lt_of_pos _ (by norm_num)
  let x : Fin 7 := ⟨a.res.toNat,by omega⟩
  have hx : digit x = ⟨a.res,0,0⟩ := by
    change (⟨((a.res.toNat : ℕ) : ℤ),0,0⟩ : Int3) = _; rw [Int.toNat_of_nonneg h0]
  have h : (a+(⟨-a.res,0,0⟩ : Int3)).res = 0 := by
    rw [res_add]; simp only [Int3.res]; omega
  obtain ⟨b,hb⟩ := res_divide h
  refine ⟨x,b,?_⟩
  apply real_inj
  have := congrArg Int3.real hb
  rw [Int3.real_add] at this
  rw [hx,Int3.real_add,←this]; simp only [Int3.real]; push_cast; ring

theorem digits_exists (q : Quat) : ∃ r k, q = digits r+scale ⟨2,-1,0⟩ k := by
  obtain ⟨x,a,ha⟩ := digit_exists q.a
  obtain ⟨y,b,hb⟩ := digit_exists q.b
  obtain ⟨z,c,hc⟩ := digit_exists q.c
  obtain ⟨w,d,hd⟩ := digit_exists q.d
  exact ⟨(x,y,z,w),⟨a,b,c,d⟩,Quat.ext ha hb hc hd⟩

theorem level_shift (p k : Quat) : Level (p+scale ⟨2,-1,0⟩ k) ↔ Level p := by
  have h (a b : Int3) : (a+(⟨2,-1,0⟩ : Int3)*b).res = a.res := by
    rw [res_add,res_scale,add_zero]; exact Int.emod_emod_of_dvd _ dvd_rfl
  change ((_ : Int3).res = 1 ∧ _ ∧ _ ∧ _) ↔ _
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨(h _ _).symm.trans a,(h _ _).symm.trans b,(h _ _).symm.trans c,(h _ _).symm.trans d⟩,
    fun ⟨a,b,c,d⟩ => ⟨(h _ _).trans a,(h _ _).trans b,(h _ _).trans c,(h _ _).trans d⟩⟩

/-- The residue as a map to the field. -/
def Int3.mod (a : Int3) : ZMod 7 := ((a.x+2*a.y+4*a.z : ℤ) : ZMod 7)
theorem mod_add (a b : Int3) : (a+b).mod = a.mod+b.mod := by
  change (Int3.add a b).mod = _; simp only [Int3.mod,Int3.add]; push_cast; ring
theorem mod_neg (a : Int3) : (-a).mod = -a.mod := by
  change (Int3.neg a).mod = _; simp only [Int3.mod,Int3.neg]; push_cast; ring
theorem mod_mul (a b : Int3) : (a*b).mod = a.mod*b.mod := by
  change (Int3.mul a b).mod = _; simp only [Int3.mod,Int3.mul]; push_cast
  have s : (7 : ZMod 7) = 0 := rfl
  linear_combination (-(a.y*b.z+a.z*b.y+a.z*b.z) : ZMod 7)*s
theorem mod_shift (a b : Int3) : (a+(⟨2,-1,0⟩ : Int3)*b).mod = a.mod := by
  rw [mod_add,mod_mul,show (⟨2,-1,0⟩ : Int3).mod = 0 by decide,zero_mul,add_zero]
theorem res_eq {a b : Int3} : a.res = b.res ↔ a.mod = b.mod := (ZMod.intCast_eq_intCast_iff _ _ 7).symm

theorem norm_shift (p k : Quat) : (p+scale ⟨2,-1,0⟩ k).nrd.res = p.nrd.res := by
  rw [res_eq]
  have ea : (p+scale ⟨2,-1,0⟩ k).a = p.a+(⟨2,-1,0⟩ : Int3)*k.a := rfl
  have eb : (p+scale ⟨2,-1,0⟩ k).b = p.b+(⟨2,-1,0⟩ : Int3)*k.b := rfl
  have ec : (p+scale ⟨2,-1,0⟩ k).c = p.c+(⟨2,-1,0⟩ : Int3)*k.c := rfl
  have ed : (p+scale ⟨2,-1,0⟩ k).d = p.d+(⟨2,-1,0⟩ : Int3)*k.d := rfl
  simp only [nrd,ea,eb,ec,ed,mod_add,mod_neg,mod_mul,show (⟨2,-1,0⟩ : Int3).mod = 0 by decide,zero_mul,add_zero]

/-! ### The cosets, by residues -/

/-- The residues of the coordinates. -/
def key (q : Quat) : ℕ × ℕ × ℕ × ℕ := (q.a.res.toNat,q.b.res.toNat,q.c.res.toNat,q.d.res.toNat)
/-- The product of residues, with T = 5, is one. -/
def hits (r : Fin 7 × Fin 7 × Fin 7 × Fin 7) (t : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (a,b,c,d) := (r.1.val,r.2.1.val,r.2.2.1.val,r.2.2.2.val)
  let (x,y,z,w) := t
  (a*x+6*(b*y)+6*(c*z)+2*(c*y)+6*(d*y)+6*(d*w)) % 7 == 1 && (a*y+b*x+c*y+c*w+2*(d*y)+6*(d*z)) % 7 == 0 &&
  (a*z+c*x+6*(b*w)+c*z+2*(c*w)+d*y) % 7 == 0 && (a*w+d*x+b*z+6*(c*y)+d*z+2*(d*w)) % 7 == 0
def keys : List (ℕ × ℕ × ℕ × ℕ) := backs.map fun t => key t.1
def one7 (r : Fin 7 × Fin 7 × Fin 7 × Fin 7) : Bool :=
  let (a,b,c,d) := (r.1.val,r.2.1.val,r.2.2.1.val,r.2.2.2.val)
  (a*a+b*b+c*c+d*d+a*c+2*(a*d)+5*(b*c)+b*d) % 7 == 1
def KEYS : List (ℕ × ℕ × ℕ × ℕ) := [(1,(0,(0,0))),(6,(0,(0,0))),(3,(3,(4,0))),(4,(4,(3,0))),(2,(4,(5,6))),(5,(3,(2,1))),(6,(2,(3,3))),(1,(5,(4,4))),(0,(3,(4,0))),(0,(4,(3,0))),(0,(3,(5,1))),(0,(4,(2,6))),(2,(2,(4,3))),(5,(5,(3,4))),(1,(2,(5,0))),(6,(5,(2,0))),(2,(0,(0,6))),(5,(0,(0,1))),(6,(2,(3,4))),(1,(5,(4,3))),(3,(3,(4,5))),(4,(4,(3,2))),(1,(1,(2,1))),(6,(6,(5,6))),(0,(2,(3,0))),(0,(5,(4,0))),(1,(1,(3,0))),(6,(6,(4,0))),(0,(0,(2,5))),(0,(0,(5,2))),(2,(6,(2,6))),(5,(1,(5,1))),(3,(0,(0,5))),(4,(0,(0,2))),(2,(1,(2,1))),(5,(6,(5,6))),(4,(2,(3,4))),(3,(5,(4,3))),(3,(0,(1,6))),(4,(0,(6,1))),(0,(1,(2,0))),(0,(6,(5,0))),(2,(6,(1,6))),(5,(1,(6,1))),(5,(5,(0,0))),(2,(2,(0,0))),(3,(3,(6,5))),(4,(4,(1,2))),(4,(0,(0,4))),(3,(0,(0,3))),(5,(0,(1,5))),(2,(0,(6,2))),(5,(1,(2,3))),(2,(6,(5,4))),(5,(6,(0,4))),(2,(1,(0,3))),(0,(0,(1,0))),(0,(0,(6,0))),(3,(4,(6,5))),(4,(3,(1,2))),(3,(3,(5,2))),(4,(4,(2,5))),(4,(0,(3,4))),(3,(0,(4,3))),(5,(0,(0,3))),(2,(0,(0,4))),(1,(6,(0,2))),(6,(1,(0,5))),(6,(0,(1,2))),(1,(0,(6,5))),(0,(5,(6,2))),(0,(2,(1,5))),(0,(6,(0,0))),(0,(1,(0,0))),(4,(2,(4,4))),(3,(5,(3,3))),(1,(1,(3,4))),(6,(6,(4,3))),(5,(4,(0,3))),(2,(3,(0,4))),(6,(0,(0,2))),(1,(0,(0,5))),(4,(5,(6,6))),(3,(2,(1,1))),(0,(6,(0,1))),(0,(1,(0,6))),(2,(4,(5,0))),(5,(3,(2,0))),(0,(5,(6,0))),(0,(2,(1,0))),(5,(0,(2,3))),(2,(0,(5,4))),(6,(6,(1,6))),(1,(1,(6,1))),(6,(1,(4,2))),(1,(6,(3,5))),(0,(0,(0,1))),(0,(0,(0,6))),(0,(4,(5,3))),(0,(3,(2,4))),(1,(5,(6,0))),(6,(2,(1,0))),(4,(3,(4,5))),(3,(4,(3,2))),(0,(4,(5,0))),(0,(3,(2,0))),(6,(5,(0,2))),(1,(2,(0,5))),(4,(4,(6,1))),(3,(3,(1,6))),(0,(5,(1,1))),(0,(2,(6,6))),(6,(0,(1,0))),(1,(0,(6,0))),(0,(4,(3,3))),(0,(3,(4,4))),(0,(4,(2,4))),(0,(3,(5,3))),(5,(2,(6,2))),(2,(5,(1,5))),(3,(4,(0,3))),(4,(3,(0,4))),(2,(3,(0,3))),(5,(4,(0,4))),(1,(2,(2,2))),(6,(5,(5,5))),(1,(5,(1,2))),(6,(2,(6,5))),(5,(1,(2,0))),(2,(6,(5,0))),(5,(1,(6,2))),(2,(6,(1,5))),(0,(6,(3,3))),(0,(1,(4,4))),(4,(5,(1,1))),(3,(2,(6,6))),(4,(5,(0,2))),(3,(2,(0,5))),(3,(6,(1,1))),(4,(1,(6,6))),(5,(2,(0,0))),(2,(5,(0,0))),(3,(2,(2,6))),(4,(5,(5,1))),(4,(2,(3,0))),(3,(5,(4,0))),(3,(5,(2,1))),(4,(2,(5,6))),(0,(1,(4,2))),(0,(6,(3,5))),(3,(1,(3,0))),(4,(6,(4,0))),(5,(6,(0,1))),(2,(1,(0,6))),(4,(2,(2,6))),(3,(5,(5,1))),(2,(2,(5,5))),(5,(5,(2,2))),(5,(6,(3,3))),(2,(1,(4,4))),(3,(0,(1,2))),(4,(0,(6,5))),(5,(3,(1,2))),(2,(4,(6,5))),(3,(2,(6,0))),(4,(5,(1,0))),(2,(2,(5,3))),(5,(5,(2,4))),(3,(3,(5,3))),(4,(4,(2,4))),(0,(4,(6,4))),(0,(3,(1,3))),(3,(4,(2,2))),(4,(3,(5,5))),(5,(2,(2,4))),(2,(5,(5,3))),(1,(1,(2,3))),(6,(6,(5,4))),(0,(1,(5,4))),(0,(6,(2,3))),(2,(5,(1,0))),(5,(2,(6,0))),(6,(6,(1,4))),(1,(1,(6,3))),(4,(5,(6,2))),(3,(2,(1,5))),(0,(2,(2,3))),(0,(5,(5,4))),(2,(6,(2,5))),(5,(1,(5,2))),(6,(2,(6,2))),(1,(5,(1,5))),(1,(6,(0,4))),(6,(1,(0,3))),(5,(5,(3,2))),(2,(2,(4,5))),(6,(5,(2,4))),(1,(2,(5,3))),(0,(6,(2,5))),(0,(1,(5,2))),(2,(1,(3,4))),(5,(6,(4,3))),(4,(2,(4,0))),(3,(5,(3,0))),(1,(6,(4,4))),(6,(1,(3,3))),(0,(2,(2,2))),(0,(5,(5,5))),(5,(0,(1,6))),(2,(0,(6,1))),(4,(4,(1,0))),(3,(3,(6,0))),(4,(2,(5,5))),(3,(5,(2,2))),(2,(4,(6,1))),(5,(3,(1,6))),(3,(4,(5,3))),(4,(3,(2,4))),(3,(2,(2,0))),(4,(5,(5,0))),(2,(3,(6,5))),(5,(4,(1,2))),(0,(5,(2,1))),(0,(2,(5,6))),(6,(5,(6,6))),(1,(2,(1,1))),(5,(0,(5,2))),(2,(0,(2,5))),(2,(1,(5,1))),(5,(6,(2,6))),(5,(3,(6,0))),(2,(4,(1,0))),(1,(6,(1,5))),(6,(1,(6,2))),(1,(0,(2,3))),(6,(0,(5,4))),(6,(1,(6,6))),(1,(6,(1,1))),(2,(2,(2,0))),(5,(5,(5,0))),(2,(6,(0,2))),(5,(1,(0,5))),(1,(0,(4,3))),(6,(0,(3,4))),(6,(6,(2,3))),(1,(1,(5,4))),(5,(2,(4,5))),(2,(5,(3,2))),(2,(3,(4,4))),(5,(4,(3,3))),(6,(2,(2,4))),(1,(5,(5,3))),(2,(0,(3,5))),(5,(0,(4,2))),(1,(1,(5,0))),(6,(6,(2,0))),(4,(4,(5,1))),(3,(3,(2,6))),(5,(2,(0,2))),(2,(5,(0,5))),(5,(4,(1,5))),(2,(3,(6,2))),(3,(0,(3,2))),(4,(0,(4,5))),(0,(4,(6,6))),(0,(3,(1,1))),(5,(5,(0,6))),(2,(2,(0,1))),(4,(3,(1,1))),(3,(4,(6,6))),(4,(2,(2,5))),(3,(5,(5,2))),(6,(5,(6,5))),(1,(2,(1,2))),(5,(3,(0,6))),(2,(4,(0,1))),(1,(3,(6,1))),(6,(4,(1,6))),(1,(0,(2,2))),(6,(0,(5,5))),(1,(2,(3,5))),(6,(5,(4,2))),(2,(2,(2,1))),(5,(5,(5,6))),(2,(4,(0,5))),(5,(3,(0,2))),(2,(4,(1,6))),(5,(3,(6,1))),(2,(3,(4,3))),(5,(4,(3,4))),(5,(4,(2,2))),(2,(3,(5,5))),(1,(0,(4,2))),(6,(0,(3,5))),(1,(4,(0,4))),(6,(3,(0,3))),(6,(2,(4,0))),(1,(5,(3,0))),(2,(3,(5,2))),(5,(4,(2,5))),(2,(5,(3,3))),(5,(2,(4,4))),(6,(2,(2,3))),(1,(5,(5,4))),(3,(4,(5,1))),(4,(3,(2,6))),(2,(6,(3,2))),(5,(1,(4,5))),(3,(0,(3,6))),(4,(0,(4,1))),(4,(5,(0,6))),(3,(2,(0,1))),(0,(1,(2,6))),(0,(6,(5,1))),(5,(2,(2,5))),(2,(5,(5,2))),(2,(1,(4,5))),(5,(6,(3,2))),(3,(0,(4,5))),(4,(0,(3,2))),(0,(2,(3,5))),(0,(5,(4,2))),(5,(6,(4,2))),(2,(1,(3,5))),(4,(3,(0,6))),(3,(4,(0,1))),(6,(1,(4,6))),(1,(6,(3,1))),(5,(0,(2,1))),(2,(0,(5,6))),(6,(1,(3,5))),(1,(6,(4,2))),(0,(0,(5,5))),(0,(0,(2,2))),(1,(2,(2,1))),(6,(5,(5,6)))]
theorem key_val : keys = KEYS := by decide +kernel
/-- The residues of the inverse. -/
def inverse7 (r : Fin 7 × Fin 7 × Fin 7 × Fin 7) : ℕ × ℕ × ℕ × ℕ :=
  ((r.1.val+r.2.2.1.val+2*r.2.2.2.val) % 7,6*r.2.1.val % 7,6*r.2.2.1.val % 7,6*r.2.2.2.val % 7)
def same7 (s t : ℕ × ℕ × ℕ × ℕ) : Bool := Nat.beq s.1 t.1 && Nat.beq s.2.1 t.2.1 && Nat.beq s.2.2.1 t.2.2.1 && Nat.beq s.2.2.2 t.2.2.2
def seen7 (r : Fin 7 × Fin 7 × Fin 7 × Fin 7) : Bool := !one7 r || KEYS.any fun t => same7 t (inverse7 r) && hits r t
theorem fast : ((List.finRange 7).all fun x => (List.finRange 7).all fun y => (List.finRange 7).all fun z =>
    (List.finRange 7).all fun w => seen7 (x,y,z,w)) = true := by decide +kernel

theorem nat_mod (a : Int3) : ((a.res.toNat : ℕ) : ZMod 7) = a.mod := by
  have h0 : 0 ≤ a.res := Int.emod_nonneg _ (by norm_num)
  have : ((a.res.toNat : ℕ) : ZMod 7) = ((a.res : ℤ) : ZMod 7) := by rw [←Int.cast_natCast,Int.toNat_of_nonneg h0]
  rw [this,Int3.mod,ZMod.intCast_eq_intCast_iff]; exact Int.mod_modEq _ _
theorem res_of {a : Int3} {n k : ℕ} (h : n % 7 = k) (e : a.mod = (n : ZMod 7)) : a.res = k := by
  have : ((a.x+2*a.y+4*a.z : ℤ) : ZMod 7) = ((n : ℤ) : ZMod 7) := by rw [Int.cast_natCast]; exact e
  have := (ZMod.intCast_eq_intCast_iff _ _ 7).mp this
  have := this.eq
  simp only [Int3.res]; push_cast at this; omega
theorem T_mod : Quat.T.mod = 5 := by decide
theorem digit_mod (x : Fin 7) : (digit x).mod = ((x.val : ℕ) : ZMod 7) := by simp [digit,Int3.mod]

theorem hits_level {r} {q : Quat} (h : hits r (key q) = true) : Level (digits r*q) := by
  obtain ⟨a,b,c,d⟩ := r
  simp only [hits,key,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := h
  have s : (7 : ZMod 7) = 0 := rfl
  have e1 : (digits (a,b,c,d)*q).a = _ := rfl
  refine ⟨res_of h1 ?_,res_of h2 ?_,res_of h3 ?_,res_of h4 ?_⟩ <;>
    [change (Quat.mul (digits (a,b,c,d)) q).a.mod = _;change (Quat.mul (digits (a,b,c,d)) q).b.mod = _;
     change (Quat.mul (digits (a,b,c,d)) q).c.mod = _;change (Quat.mul (digits (a,b,c,d)) q).d.mod = _] <;>
    simp only [Quat.mul,digits,mod_add,mod_neg,mod_mul,T_mod,digit_mod,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,nat_mod] <;>
    generalize ((a.val : ℕ) : ZMod 7) = a <;> generalize ((b.val : ℕ) : ZMod 7) = b <;>
    generalize ((c.val : ℕ) : ZMod 7) = c <;> generalize ((d.val : ℕ) : ZMod 7) = d <;>
    generalize q.a.mod = x <;> generalize q.b.mod = y <;> generalize q.c.mod = z <;> generalize q.d.mod = w
  · linear_combination (-(b*y+c*z+c*y+d*y+d*w))*s
  · linear_combination (-(d*y+d*z))*s
  · linear_combination (-(b*w+c*w))*s
  · linear_combination (-(c*y+d*w))*s

theorem one_mod {r} (h : (digits r).nrd.res = 1) : one7 r = true := by
  obtain ⟨a,b,c,d⟩ := r
  simp only [one7,beq_iff_eq]
  have s : (7 : ZMod 7) = 0 := rfl
  have e := (res_eq (a:=(digits (a,b,c,d)).nrd) (b:=⟨1,0,0⟩)).mp (h.trans (by decide))
  rw [show (⟨1,0,0⟩ : Int3).mod = 1 by decide] at e
  simp only [nrd,digits,mod_add,mod_neg,mod_mul,T_mod,digit_mod] at e
  have : ((a.val*a.val+b.val*b.val+c.val*c.val+d.val*d.val+a.val*c.val+2*(a.val*d.val)+5*(b.val*c.val)+b.val*d.val : ℕ) : ZMod 7) = ((1:ℕ) : ZMod 7) := by
    push_cast; linear_combination e+((a.val:ZMod 7)*d.val)*s
  exact (ZMod.natCast_eq_natCast_iff' _ _ 7).mp this

theorem coset_table (r) (h : (digits r).nrd.res = 1) : ∃ j m b, Level (digits r*back j m b) := by
  obtain ⟨x,y,z,w⟩ := r
  have c := fast
  simp only [List.all_eq_true,List.mem_finRange,forall_const] at c
  have c := c x y z w
  simp only [seen7,one_mod h,Bool.not_true,Bool.false_or,List.any_eq_true,Bool.and_eq_true] at c
  obtain ⟨t,ht,-,l⟩ := c
  rw [←key_val,keys,List.mem_map] at ht
  obtain ⟨t,ht,rfl⟩ := ht
  have l := hits_level l
  simp only [backs,List.mem_flatMap,List.mem_finRange,true_and,List.mem_cons,List.not_mem_nil,or_false] at ht
  obtain ⟨j,m,e|e⟩ := ht
  · exact ⟨j,m,true,by rw [e] at l; exact l⟩
  · exact ⟨j,m,false,by rw [e] at l; exact l⟩

end
end Klein.Order
