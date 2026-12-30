import NMeasure
import AMark
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! # A one-holed torus from its group
Let `U` be a one-holed torus on the surface, and let a connected component of its
preimage in the hyperbolic plane be given. The stabilizer of the component is the
fundamental group of `U`. Its lift to `SL₂(ℝ)`, the frames and the loops of the
curves in `U` are constructed here. What is cited is that this group is free on two
elements of intersection one, that a simple closed curve is a basis element, that
two curves which cross once form a basis, and two theorems of Nielsen on
the free group of rank two. -/
namespace Klein.Fuchs
open Primitive Primitive.Lifted Real Set
open Primitive.Lifted.Darts (Catalog)
open Pf.Homology Short
open Spline.Deck.Patches.Window
open Spline.Deck.Patches.Window.SpinLift Spline.Deck.Patches.Window.Handle
open scoped Pointwise
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 34000

abbrev M2 := Spline.Axis.Matrix2
local infixl:70 " ⬝ " => Spline.Axis.mul

/-! ### Matrices of Lorentz transformations -/

/-- The matrix `A` acts on symmetric matrices as `L` acts on vectors. -/
def Covers (A : M2) (L : Space → Space) : Prop := determinant A = 1 ∧ ∀ p, SpinLift.encode (L p) = move A (SpinLift.encode p)

theorem Covers.comp {A B : M2} {L M : Space → Space} (a : Covers A L) (b : Covers B M) :
    Covers (A ⬝ B) (L ∘ M) :=
  ⟨by rw [det_mul,a.1,b.1,one_mul],fun p => by rw [Function.comp_apply,a.2,b.2,comp_move]⟩

theorem covers_carry {p : Space} (h : upper p) : ∃ A, Covers A (carry p) := by
  obtain ⟨a,b,c⟩ := p
  obtain ⟨g1,g2,_⟩ := relations h
  have pos : 0 < 1+a := by have := h.2; simp only at this; linarith
  let r := √(2*(1+a))
  have hr : r⁻¹*r⁻¹ = (1+a)⁻¹/2 := by
    rw [←_root_.mul_inv]
    change (√(2*(1+a))*√(2*(1+a)))⁻¹ = _
    rw [mul_self_sqrt (by positivity),_root_.mul_inv]; ring
  refine ⟨⟨(1+a+b)*r⁻¹,c*r⁻¹,c*r⁻¹,(1+a-b)*r⁻¹⟩,?_,?_⟩
  · simp only [determinant]
    linear_combination ((1+a)^2-b^2-c^2)*hr+g1+(1+a)⁻¹/2*g2
  · rintro ⟨t,x,y⟩
    apply matrix_ext <;> simp only [SpinLift.encode,carry,move,Spline.Axis.mul,tp]
    · linear_combination -((1+a+b)^2*(t+x)+2*(1+a+b)*c*y+c^2*(t-x))*hr+
        (-a*t-b*t-b*x-c*y-x)*g1+(1+a)⁻¹/2*(t-x)*g2
    · linear_combination -((1+a+b)*c*(t+x)+((1+a+b)*(1+a-b)+c^2)*y+c*(1+a-b)*(t-x))*hr+(-c*t-y)*g1-(1+a)⁻¹/2*y*g2
    · linear_combination -((1+a+b)*c*(t+x)+((1+a+b)*(1+a-b)+c^2)*y+c*(1+a-b)*(t-x))*hr+(-c*t-y)*g1-(1+a)⁻¹/2*y*g2
    · linear_combination -(c^2*(t+x)+2*(1+a-b)*c*y+(1+a-b)^2*(t-x))*hr+
        (-a*t+b*t-b*x-c*y+x)*g1+(1+a)⁻¹/2*(t+x)*g2

theorem covers_turn (θ : ℝ) : Covers ⟨cos (θ/2),-sin (θ/2),sin (θ/2),cos (θ/2)⟩
    (fun p => (p.1,cos θ*p.2.1-sin θ*p.2.2,sin θ*p.2.1+cos θ*p.2.2)) := by
  have c : cos θ = cos (θ/2)^2-sin (θ/2)^2 := by rw [←cos_two_mul']; ring_nf
  have s : sin θ = 2*sin (θ/2)*cos (θ/2) := by rw [←sin_two_mul]; ring_nf
  have e := sin_sq_add_cos_sq (θ/2)
  refine ⟨by simp only [determinant]; linear_combination e,?_⟩
  rintro ⟨t,x,y⟩
  apply matrix_ext <;> simp only [SpinLift.encode,move,Spline.Axis.mul,tp,c,s]
  · linear_combination -t*e
  · ring
  · ring
  · linear_combination -t*e

theorem Lorentz.covered {L : Lin} (h : Lorentz L) : ∃ A, Covers A L := by
  have up : upper (L Lifted.base) := (h.time _).mpr baseOk
  obtain ⟨A,hA⟩ := covers_carry up
  let R : Lin := L.trans (carryEquiv up).symm
  have hR : Lorentz R := h.trans (carry_lorentz up).symm
  have rb : R Lifted.base = Lifted.base := by
    apply (carryEquiv up).injective
    change carryEquiv up ((carryEquiv up).symm _) = _
    rw [(carryEquiv up).apply_symm_apply,carryEquiv_apply,carry_base]; rfl
  let e : Space := (0,1,0)
  let f : Space := (0,0,1)
  have e0 : (R e).1 = 0 := by
    have := hR.inner e Lifted.base; rw [rb] at this
    simpa [e,lor,Lifted.dot,Lifted.base] using this
  have f0 : (R f).1 = 0 := by
    have := hR.inner f Lifted.base; rw [rb] at this
    simpa [f,lor,Lifted.dot,Lifted.base] using this
  have ee : (R e).2.1^2+(R e).2.2^2 = 1 := by
    have := hR.inner e e
    simp only [lor,Lifted.dot,e0] at this; simp only [e] at this ⊢; linarith
  have ff : (R f).2.1^2+(R f).2.2^2 = 1 := by
    have := hR.inner f f
    simp only [lor,Lifted.dot,f0] at this; simp only [f] at this ⊢; linarith
  have d : (R e).2.1*(R f).2.2-(R e).2.2*(R f).2.1 = 1 := by
    have := hR.volume Lifted.base e f; rw [rb] at this
    simp only [Darts.Project.det3,Lifted.det,Lifted.base,e0,f0] at this; simp only [e,f] at this ⊢; linarith
  have f1 : (R f).2.1 = -(R e).2.2 := by nlinarith [sq_nonneg ((R f).2.1+(R e).2.2),sq_nonneg ((R f).2.2-(R e).2.1)]
  have f2 : (R f).2.2 = (R e).2.1 := by nlinarith [sq_nonneg ((R f).2.1+(R e).2.2),sq_nonneg ((R f).2.2-(R e).2.1)]
  obtain ⟨θ,hc,hs⟩ : ∃ θ, (R e).2.1 = cos θ ∧ (R e).2.2 = sin θ := by
    refine ⟨Complex.arg ⟨(R e).2.1,(R e).2.2⟩,?_,?_⟩
    · rw [Complex.cos_arg (by intro z; have := Complex.ext_iff.mp z; simp only [Complex.zero_re,Complex.zero_im] at this; nlinarith)]
      simp [Complex.norm_def,Complex.normSq_apply,←sq,ee]
    · rw [Complex.sin_arg]
      simp [Complex.norm_def,Complex.normSq_apply,←sq,ee]
  have hr : ⇑R = fun p => (p.1,cos θ*p.2.1-sin θ*p.2.2,sin θ*p.2.1+cos θ*p.2.2) := by
    funext p
    have k : p = p.1 • Lifted.base+p.2.1 • e+p.2.2 • f := by ext <;> simp [Lifted.base,e,f]
    conv_lhs => rw [k]
    rw [map_add,map_add,map_smul,map_smul,map_smul,rb]
    ext <;> simp only [Lifted.base,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,e0,f0,f1,f2,hc,hs] <;> ring
  have c := hA.comp (covers_turn θ)
  rw [←hr] at c
  refine ⟨_,c.1,fun p => ?_⟩
  rw [←c.2]
  change SpinLift.encode (L p) = SpinLift.encode (carryEquiv up ((carryEquiv up).symm (L p)))
  rw [(carryEquiv up).apply_symm_apply]

#print axioms Lorentz.covered

/-! ### Two theorems of Nielsen -/

abbrev F2 := FreeGroup Bool

/-- The exponent sums of a word. -/
def expo : F2 →* Multiplicative (ℤ × ℤ) :=
  FreeGroup.lift fun b => Multiplicative.ofAdd (if b then (0,1) else (1,0))

/-- Nielsen 1917, proved in `NNielsen`. Two elements that generate the free group of rank two form a basis. -/
def NielsenPairs : Prop := ∀ x y : F2, generate x y → ∃ f : F2 ≃* F2, f (FreeGroup.of false) = x ∧ f (FreeGroup.of true) = y

/-- Nielsen 1917, proved in `NNielsen`. An automorphism of the free group of rank two that
acts trivially on the abelianization is inner. -/
def NielsenInner : Prop := ∀ f : F2 ≃* F2, (∀ x, expo (f x) = expo x) → ∃ t, ∀ x, t*x = f x*t

theorem generate_map {H K : Type} [Group H] [Group K] {x y : H} (d : generate x y) (φ : H ≃* K) : generate (φ x) (φ y) := by
  intro P e m i hx hy z
  have := d (fun w => P (φ w)) (by simpa using e) (fun a b p q => by simpa using m _ _ p q)
    (fun a p => by simpa using i _ p) hx hy (φ.symm z)
  simpa using this

theorem free_generate : generate (FreeGroup.of false : F2) (FreeGroup.of true) := by
  intro P e m i hx hy z
  have g (b : Bool) : P (FreeGroup.of b) := by cases b <;> assumption
  induction z using FreeGroup.induction_on with
  | C1 => exact e
  | Cp b => exact g b
  | Ci b _ => exact i _ (g b)
  | Cm x y p q => exact m _ _ p q

/-! ### The torus -/
variable {S : SurfaceGroup} {l : ℕ → ℝ} {G : Geodesics S l}

/-- A one-holed torus `U` given by its fundamental group. The set `sheet` is a
connected component of the preimage of `U`. The last four fields are the classical
facts on simple closed curves in a one-holed torus. -/
structure TorusGroup (H : Homology G) (Y : Catalog H.cycles) (U : Y.Surface) where
  sheet : Set Sky
  connected : IsPreconnected sheet
  above : ∀ p ∈ sheet, S.cls p ∈ Y.inside U
  full : ∀ x ∈ Y.inside U, ∃ p ∈ sheet, S.cls p = x
  maximal : ∀ A : Set Sky, IsPreconnected A → (A ∩ sheet).Nonempty → (∀ p ∈ A, S.cls p ∈ Y.inside U) → A ⊆ sheet
  free : F2 ≃* MulAction.stabilizer S.Δ sheet
  orientation : intersection (H.H (free (FreeGroup.of false)).val).toAdd (H.H (free (FreeGroup.of true)).val).toAdd = 1
  simple : ∀ i, Interior Y U i → ∀ (γ : MulAction.stabilizer S.Δ sheet) (b : S.Δ), (∀ s, b • G.lift i s ∈ sheet) →
    γ.val = b*G.axis i*b⁻¹ → primary γ
  cross : ∀ i j, Interior Y U i → Interior Y U j → H.cycles.surface.meet i j = 1 →
    ∀ (γ δ : MulAction.stabilizer S.Δ sheet) (b c : S.Δ) (s t : ℝ), b • G.lift i s = c • G.lift j t →
    (∀ s, b • G.lift i s ∈ sheet) → (∀ t, c • G.lift j t ∈ sheet) →
    γ.val = b*G.axis i*b⁻¹ → δ.val = c*G.axis j*c⁻¹ → generate γ δ

namespace TorusGroup
variable {H : Homology G} {Y : Catalog H.cycles} {U : Y.Surface} (T : TorusGroup H Y U)

theorem cls_smul (γ : S.Δ) (p : Sky) : S.cls (γ • p) = S.cls p := (S.cls_eq.mpr ⟨γ,rfl⟩).symm

theorem returns {γ : S.Δ} {p : Sky} (hp : p ∈ T.sheet) (h : γ • p ∈ T.sheet) : γ ∈ MulAction.stabilizer S.Δ T.sheet := by
  have k (δ : S.Δ) (q : Sky) (hq : q ∈ T.sheet) (hd : δ • q ∈ T.sheet) : δ • T.sheet ⊆ T.sheet := by
    refine T.maximal _ (T.connected.image _ (continuous_const_smul δ).continuousOn) ⟨δ • q,smul_mem_smul_set hq,hd⟩ ?_
    rintro _ ⟨r,hr,rfl⟩
    change S.cls (δ • r) ∈ _
    rw [cls_smul]; exact T.above r hr
  rw [MulAction.mem_stabilizer_iff]
  refine (k γ p hp h).antisymm (subset_smul_set_iff.mpr (k γ⁻¹ (γ • p) h ?_))
  rwa [inv_smul_smul]

abbrev Group := MulAction.stabilizer S.Δ T.sheet

/-! #### Homology -/

def ab (x : T.Group) : Coordinates := (H.H x.val).toAdd

theorem ab_mul (x y : T.Group) : T.ab (x*y) = T.ab x+T.ab y := by
  simp only [ab,Subgroup.coe_mul,map_mul,toAdd_mul]

theorem inter_add (u v w : Coordinates) : intersection (u+v) w = intersection u w+intersection v w := by
  simp only [intersection,Pi.add_apply]; ring
theorem inter_add' (u v w : Coordinates) : intersection u (v+w) = intersection u v+intersection u w := by
  simp only [intersection,Pi.add_apply]; ring
theorem inter_self (u : Coordinates) : intersection u u = 0 := by
  simp only [intersection]; ring

/-- The exponent sums of an element, from its homology class. -/
def count : F2 →* Multiplicative (ℤ × ℤ) where
  toFun x := Multiplicative.ofAdd (intersection (T.ab (T.free x)) (T.ab (T.free (FreeGroup.of true))),
    intersection (T.ab (T.free (FreeGroup.of false))) (T.ab (T.free x)))
  map_one' := by
    have z : T.ab (T.free 1) = 0 := by simp [ab]
    have a (v : Coordinates) : intersection 0 v = 0 := by simp [intersection]
    have b (v : Coordinates) : intersection v 0 = 0 := by simp [intersection]
    rw [z,a,b]; rfl
  map_mul' x y := by
    rw [map_mul,T.ab_mul,inter_add,inter_add']; rfl

theorem count_eq : T.count = expo := by
  have o : intersection (T.ab (T.free (FreeGroup.of false))) (T.ab (T.free (FreeGroup.of true))) = 1 := T.orientation
  ext b
  all_goals cases b <;> simp [count,expo,o,inter_self]

def homology (pairs : NielsenPairs) (inner : NielsenInner) : Handle.Homology T.Group where
  ab := T.ab
  add := T.ab_mul
  a := T.free (FreeGroup.of false)
  b := T.free (FreeGroup.of true)
  basis := generate_map free_generate T.free
  orientation := T.orientation
  change x y d := by
    obtain ⟨f,hx,hy⟩ := pairs _ _ (generate_map d T.free.symm)
    refine ⟨(T.free.symm.trans f).trans T.free,?_,?_⟩ <;>
      simp [hx,hy]
  kernel f h := by
    obtain ⟨t,ht⟩ := inner ((T.free.trans f).trans T.free.symm) (fun x => by
      rw [←T.count_eq]
      simp only [count,MonoidHom.coe_mk,OneHom.coe_mk,MulEquiv.trans_apply,MulEquiv.apply_symm_apply,h])
    refine ⟨T.free t,fun x => ?_⟩
    have := congrArg T.free (ht (T.free.symm x))
    simpa using this

/-! #### The lift to `SL₂(ℝ)` -/

abbrev SL2 := Matrix.SpecialLinearGroup (Fin 2) ℝ
def read (M : SL2) : M2 := ⟨M.val 0 0,M.val 0 1,M.val 1 0,M.val 1 1⟩
theorem read_mul (M N : SL2) : read (M*N) = read M ⬝ read N := by
  apply matrix_ext <;> simp [read,Spline.Axis.mul,Matrix.mul_apply,Fin.sum_univ_two]
theorem read_det (M : SL2) : determinant (read M) = 1 := by
  have := M.property; rw [Matrix.det_fin_two] at this; exact this

theorem generator (b : Bool) : ∃ M : SL2, Covers (read M) (T.free (FreeGroup.of b)).val.val := by
  obtain ⟨A,hA⟩ := (S.lorentz _ (T.free (FreeGroup.of b)).val.property).covered
  refine ⟨⟨!![A.a,A.b;A.c,A.d],?_⟩,?_⟩
  · rw [Matrix.det_fin_two_of]; exact hA.1
  · exact hA

def matrix : F2 →* SL2 := FreeGroup.lift fun b => (T.generator b).choose

theorem matrix_covers (x : F2) : Covers (read (T.matrix x)) (T.free x).val.val := by
  have g (b : Bool) : Covers (read (T.matrix (FreeGroup.of b))) (T.free (FreeGroup.of b)).val.val := by
    rw [matrix,FreeGroup.lift.of]; exact (T.generator b).choose_spec
  have one : read 1 = eye := by apply matrix_ext <;> simp [read,eye]
  refine free_generate (fun x => Covers (read (T.matrix x)) (T.free x).val.val) ?_ ?_ ?_ (g false) (g true) x
  · refine ⟨read_det _,fun p => ?_⟩
    rw [map_one,map_one,one,move_eye]; rfl
  · intro x y hx hy
    simp only [map_mul,read_mul]
    exact hx.comp hy
  · intro x h
    refine ⟨read_det _,fun p => ?_⟩
    rw [map_inv,map_inv T.matrix]
    have k := h.2 ((T.free x).val.val.symm p)
    rw [ContinuousLinearEquiv.apply_symm_apply] at k
    rw [k,←comp_move,←read_mul,inv_mul_cancel,one,move_eye]; rfl

def holonomy : SpinLift.Representation T.Group where
  rho x := read (T.matrix (T.free.symm x))
  det _ := read_det _
  mult x y := by rw [map_mul,map_mul,read_mul]

theorem holonomy_covers (x : T.Group) : Covers (T.holonomy.rho x) x.val.val := by
  have := T.matrix_covers (T.free.symm x)
  rwa [T.free.apply_symm_apply] at this

/-! #### Frames and loops -/

theorem home_exists (x : S.Point) (h : x ∈ Y.inside U) : ∃ γ : S.Δ, γ • S.rep x ∈ T.sheet := by
  obtain ⟨p,hp,e⟩ := T.full x h
  obtain ⟨γ,hγ⟩ := S.cls_eq.mp ((S.cls_rep x).trans e.symm)
  exact ⟨γ,by rwa [show γ • S.rep x = p from Subtype.ext hγ]⟩

open Classical in
/-- The deck element that brings the chosen point of a fibre into the sheet. -/
def home (x : S.Point) : S.Δ := if h : x ∈ Y.inside U then (T.home_exists x h).choose else 1

theorem home_spec {x : S.Point} (h : x ∈ Y.inside U) : T.home x • S.rep x ∈ T.sheet := by
  rw [home,dif_pos h]; exact (T.home_exists x h).choose_spec

def place (x : S.Point) : Lin := (S.F x).trans (T.home x).val
theorem place_lorentz (x : S.Point) : Lorentz (T.place x) := (S.F_lorentz x).trans (S.lorentz _ (T.home x).property)
def frame (x : S.Point) : M2 := (T.place_lorentz x).covered.choose
theorem frame_covers (x : S.Point) : Covers (T.frame x) (T.place x) := (T.place_lorentz x).covered.choose_spec

def along (i : ℕ) (s : ℝ) : S.Δ := T.home (G.path i s)*G.turn i s

theorem along_start (i : ℕ) (s : ℝ) : T.along i s • G.lift i s = T.home (G.path i s) • S.rep (G.path i s) := by
  rw [along,mul_smul]
  congr 1
  exact Subtype.ext ((G.turn_spec i s).trans (S.F_base _))

theorem along_sheet {i : ℕ} (h : Y.carries U i) (s t : ℝ) : T.along i s • G.lift i t ∈ T.sheet := by
  have c : Continuous fun t => T.along i s • G.lift i t := by
    refine (continuous_const_smul (T.along i s)).comp (Continuous.subtype_mk ((G.pose i).continuous.comp ?_) _)
    unfold ray; fun_prop
  refine T.maximal (range fun t => T.along i s • G.lift i t) (isPreconnected_range c)
    ⟨_,⟨s,rfl⟩,?_⟩ ?_ ⟨t,rfl⟩
  · change T.along i s • G.lift i s ∈ _
    rw [T.along_start]; exact T.home_spec (h s)
  · rintro _ ⟨r,rfl⟩
    change S.cls (T.along i s • G.lift i r) ∈ _
    rw [cls_smul]; exact h r

theorem along_axis (i : ℕ) (s : ℝ) : T.home (G.path i s)*G.drive i s*(T.home (G.path i s))⁻¹ =
    T.along i s*G.axis i*(T.along i s)⁻¹ := by
  rw [along,Geodesics.drive]; group

theorem loop_mem {i : ℕ} (h : Y.carries U i) (s : ℝ) :
    T.along i s*G.axis i*(T.along i s)⁻¹ ∈ MulAction.stabilizer S.Δ T.sheet := by
  apply T.returns (T.along_sheet h s s)
  have e : (T.along i s*G.axis i*(T.along i s)⁻¹) • T.along i s • G.lift i s = T.along i s • G.lift i (l i+s) := by
    rw [mul_smul,mul_smul,inv_smul_smul]
    congr 1
    apply Subtype.ext
    exact (G.shift i _).trans (congrArg (G.pose i) (boost_ray _ _))
  rw [e]; exact T.along_sheet h s _

open Classical in
def loop (i : ℕ) (s : ℝ) : T.Group :=
  if h : Y.carries U i then ⟨_,T.loop_mem h s⟩ else 1

theorem loop_val {i : ℕ} (h : Y.carries U i) (s : ℝ) : (T.loop i s).val = T.along i s*G.axis i*(T.along i s)⁻¹ := by
  rw [loop,dif_pos h]

/-- The complete marking data of the torus. -/
def data (pairs : NielsenPairs) (inner : NielsenInner) : TorusData Y U where
  H := T.Group
  cycles := T.homology pairs inner
  hol := T.holonomy
  frame := T.frame
  regular p := (T.frame_covers p).1
  loop := T.loop
  inclusion i hi s := by
    change (H.H (T.loop i s).val).toAdd = (H.H (G.axis i)).toAdd
    refine congrArg Multiplicative.toAdd ?_
    rw [T.loop_val hi.1,map_mul,map_mul,map_inv,mul_comm (H.H (T.along i s)),mul_inv_cancel_right]
  simple i hi s := T.simple i hi _ _ (T.along_sheet hi.1 s) (T.loop_val hi.1 s)
  pair i j hi hj m s t e := by
    refine T.cross i j hi hj m _ _ _ _ s t ?_ (T.along_sheet hi.1 s) (T.along_sheet hj.1 t) (T.loop_val hi.1 s) (T.loop_val hj.1 t)
    have e' : G.path i s = G.path j t := e
    rw [T.along_start,T.along_start,e']
  shift i hi s r := by
    change move (T.holonomy.rho (T.loop i s)) (move (T.frame (G.path i s)) (SpinLift.encode (ray r (G.tangent i s)))) =
      move (T.frame (G.path i s)) (SpinLift.encode (ray (r+l i) (G.tangent i s)))
    rw [←(T.frame_covers _).2,←(T.holonomy_covers _).2,←(T.frame_covers _).2,T.loop_val hi.1,←T.along_axis]
    congr 1
    have d := G.drive_pow i s 1 r
    rw [zpow_one,Int.cast_one,one_mul] at d
    change (T.home _).val ((G.drive i s).val ((T.home _).val.symm ((T.home _).val _))) = (T.home _).val _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact congrArg (T.home _).val d

#print axioms data
end TorusGroup
end
end Klein.Fuchs
