import AFrames
import APlaneCut

/-! # The covering data of a competitor from its group
A closed oriented hyperbolic surface is the quotient of the hyperboloid by a
discrete group of Lorentz transformations. The covering, its frames, the closed
geodesics with their tangents, the deck group and the topology used in the
comparison are constructed here from the group and the list of its primitive
closed geodesics. -/
namespace Klein.Fuchs
open Primitive Primitive.Lifted Darts.Project Real Pants.Weave.Paving Set
open Pf Pf.Homology Short
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

abbrev Lin := Space ≃L[ℝ] Space

/-- Orientation and time preserving Lorentz transformations. -/
structure Lorentz (L : Lin) : Prop where
  time : ∀ p, upper (L p) ↔ upper p
  inner : ∀ p q, lor (L p) (L q) = lor p q
  volume : ∀ p q r, det3 (L p) (L q) (L r) = det3 p q r

theorem Lorentz.symm {L : Lin} (h : Lorentz L) : Lorentz L.symm where
  time p := by rw [←h.time,L.apply_symm_apply]
  inner p q := by rw [←h.inner,L.apply_symm_apply,L.apply_symm_apply]
  volume p q r := by rw [←h.volume,L.apply_symm_apply,L.apply_symm_apply,L.apply_symm_apply]

theorem Lorentz.trans {L M : Lin} (h : Lorentz L) (k : Lorentz M) : Lorentz (L.trans M) where
  time p := (k.time _).trans (h.time p)
  inner p q := (k.inner _ _).trans (h.inner p q)
  volume p q r := (k.volume _ _ _).trans (h.volume p q r)

def motionOf {L : Lin} (h : Lorentz L) : Motion := ⟨L,h.time,h.inner,h.volume⟩

/-! ### A transformation carrying the base point to a given point -/

def carry (p : Space) (v : Space) : Space :=
  let k := (1+p.1)⁻¹
  let m := (p.2.1*v.2.1+p.2.2*v.2.2)*k
  (p.1*v.1+p.2.1*v.2.1+p.2.2*v.2.2,p.2.1*v.1+v.2.1+p.2.1*m,p.2.2*v.1+v.2.2+p.2.2*m)

def mirrorPoint (p : Space) : Space := (p.1,-p.2.1,-p.2.2)

theorem relations {a b c : ℝ} (h : upper (a,b,c)) :
    (1+a)⁻¹*(1+a) = 1 ∧ a^2-b^2-c^2 = 1 ∧ (1+a)⁻¹*(b^2+c^2) = a-1 := by
  obtain ⟨h1,h2⟩ := h
  simp only [lor,Lifted.dot] at h1
  simp only at h2
  have n : 1+a ≠ 0 := by positivity
  have k := inv_mul_cancel₀ n
  refine ⟨k,by linarith,?_⟩
  linear_combination (a-1)*k-(1+a)⁻¹*h1

theorem carry_inverse {p : Space} (h : upper p) (v : Space) : carry (mirrorPoint p) (carry p v) = v := by
  obtain ⟨a,b,c⟩ := p
  obtain ⟨t,x,y⟩ := v
  obtain ⟨g1,g2,g3⟩ := relations h
  simp only [carry,mirrorPoint]
  generalize (1+a)⁻¹ = k at *
  ext
  · linear_combination t*g2+(-b*x-c*y)*g3
  · linear_combination (b*(b*x+c*y))*g1+(b*(b*k*x+c*k*y+t))*g3
  · linear_combination (c*(b*x+c*y))*g1+(c*(b*k*x+c*k*y+t))*g3

theorem mirror_upper {p : Space} (h : upper p) : upper (mirrorPoint p) := by
  refine ⟨?_,h.2⟩
  have := h.1
  simp only [lor,Lifted.dot,mirrorPoint] at this ⊢
  linarith

theorem mirror_twice (p : Space) : mirrorPoint (mirrorPoint p) = p := by ext <;> simp [mirrorPoint]

def carryLin (p : Space) : Space →ₗ[ℝ] Space where
  toFun := carry p
  map_add' u v := by ext <;> simp [carry] <;> ring
  map_smul' r v := by ext <;> simp [carry] <;> ring

def carryEquiv {p : Space} (h : upper p) : Lin :=
  LinearEquiv.toContinuousLinearEquiv
    { carryLin p with
      invFun := carry (mirrorPoint p)
      left_inv := carry_inverse h
      right_inv := fun v => by
        have k := carry_inverse (mirror_upper h) v
        rwa [mirror_twice] at k }

theorem carryEquiv_apply {p : Space} (h : upper p) (v : Space) : carryEquiv h v = carry p v := rfl

theorem carry_base {p : Space} : carry p Lifted.base = p := by
  ext <;> simp [carry,Lifted.base]

theorem lor_carry {p : Space} (h : upper p) (u v : Space) : lor (carry p u) (carry p v) = lor u v := by
  obtain ⟨a,b,c⟩ := p
  obtain ⟨t,x,y⟩ := u
  obtain ⟨T,X,Y⟩ := v
  obtain ⟨g1,g2,g3⟩ := relations h
  simp only [carry,lor,Lifted.dot]
  generalize (1+a)⁻¹ = k at *
  linear_combination (-(X*b + Y*c)*(b*x + c*y))*g1 + (T*t)*g2 +
    (-T*b*x - T*c*y - X*b^2*k*x - X*b*c*k*y - X*b*t - Y*b*c*k*x - Y*c^2*k*y - Y*c*t)*g3

/-- The product of two future points is positive. -/
theorem lor_pos {p q : Space} (hp : upper p) (hq : upper q) : 0 < lor p q := by
  obtain ⟨a,b,c⟩ := p
  obtain ⟨t,x,y⟩ := q
  obtain ⟨_,g2,_⟩ := relations hp
  obtain ⟨_,k2,_⟩ := relations hq
  have h2 : 0 < a := hp.2
  have h3 : 0 < t := hq.2
  change 0 < a*t-(b*x+c*y)
  have : (b*x+c*y)^2 < (a*t)^2 := by
    have e : (a*t)^2-(b*x+c*y)^2 = 1+(b^2+c^2)+(x^2+y^2)+(b*y-c*x)^2 := by
      linear_combination t^2*g2+(1+b^2+c^2)*k2
    nlinarith [sq_nonneg (b*y-c*x),sq_nonneg b,sq_nonneg c,sq_nonneg x,sq_nonneg y]
  linarith [lt_of_pow_lt_pow_left₀ 2 (by positivity) this]

theorem carry_time {p : Space} (h : upper p) {v : Space} (hv : upper v) : upper (carry p v) := by
  refine ⟨(lor_carry h v v).trans hv.1,?_⟩
  have := lor_pos (mirror_upper h) hv
  simp only [lor,Lifted.dot,mirrorPoint] at this
  change 0 < p.1*v.1+p.2.1*v.2.1+p.2.2*v.2.2
  linarith

theorem carry_lorentz {p : Space} (h : upper p) : Lorentz (carryEquiv h) where
  time v := by
    refine ⟨fun k => ?_,carry_time h⟩
    have := carry_time (mirror_upper h) k
    rwa [carryEquiv_apply,carry_inverse h] at this
  inner := lor_carry h
  volume u v w := by
    obtain ⟨a,b,c⟩ := p
    obtain ⟨t,x,y⟩ := u
    obtain ⟨T,X,Y⟩ := v
    obtain ⟨U,V,W⟩ := w
    obtain ⟨g1,_,g3⟩ := relations h
    simp only [carryEquiv_apply,det3,carry,Lifted.det]
    generalize (1+a)⁻¹ = k at *
    linear_combination (-(b^2 + c^2)*(-T*V*y + T*W*x + U*X*y - U*Y*x + V*Y*t - W*X*t))*g1 +
      (-T*V*y + T*W*x + U*X*y - U*Y*x + V*Y*t - W*X*t)*g3

/-! ### Boosts -/

theorem boost_add (d e : ℝ) (p : Space) : boost d (boost e p) = boost (d+e) p := by
  ext <;> simp only [boost,cosh_add,sinh_add] <;> ring

theorem boost_zero (p : Space) : boost 0 p = p := by ext <;> simp [boost]

theorem boost_ray (d s : ℝ) : boost d (ray s (1,0)) = ray (d+s) (1,0) := by
  ext <;> (simp [boost,ray,cosh_add,sinh_add]; try ring)

/-- The half turn, which reverses boosts. -/
def flipLin : Lin := LinearEquiv.toContinuousLinearEquiv
  { toFun := mirrorPoint
    map_add' := fun u v => by ext <;> simp [mirrorPoint,add_comm]
    map_smul' := fun r v => by ext <;> simp [mirrorPoint]
    invFun := mirrorPoint
    left_inv := mirror_twice
    right_inv := mirror_twice }

theorem flip_apply (p : Space) : flipLin p = mirrorPoint p := rfl

theorem flip_lorentz : Lorentz flipLin where
  time p := ⟨fun h => by simpa [flip_apply,mirror_twice] using mirror_upper h,mirror_upper⟩
  inner p q := by simp [flip_apply,mirrorPoint,lor,Lifted.dot]
  volume p q r := by simp [flip_apply,mirrorPoint,det3,Lifted.det]

theorem flip_boost (d : ℝ) (p : Space) : flipLin (boost (-d) p) = boost d (flipLin p) := by
  ext <;> (simp [flip_apply,mirrorPoint,boost]; try ring)

theorem boost_moves {d : ℝ} (hd : d ≠ 0) {p : Space} (h : upper p) : boost d p ≠ p := by
  intro e
  have k := lower h d
  rw [e,h.1] at k
  exact absurd (one_lt_cosh.mpr hd) (not_lt.mpr k)

/-! ### The group and its geodesics -/

abbrev Sky := {p : Space // upper p}

/-- A discrete group of orientation preserving isometries of the hyperbolic plane. -/
structure SurfaceGroup where
  Δ : Subgroup Lin
  lorentz : ∀ γ ∈ Δ, Lorentz γ

namespace SurfaceGroup
variable (S : SurfaceGroup)

instance : MulAction S.Δ Sky where
  smul γ p := ⟨γ.val p.val,((S.lorentz _ γ.property).time _).mpr p.property⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext rfl

theorem smul_val (γ : S.Δ) (p : Sky) : (γ • p).val = γ.val p.val := rfl

/-- The surface. -/
def Point := Quotient (MulAction.orbitRel S.Δ Sky)

def cls (p : Sky) : S.Point := Quotient.mk _ p

theorem cls_eq {p q : Sky} : S.cls p = S.cls q ↔ ∃ γ : S.Δ, γ.val p.val = q.val := by
  refine Quotient.eq.trans ?_
  change p ∈ MulAction.orbit S.Δ q ↔ _
  constructor
  · rintro ⟨γ,h⟩
    refine ⟨γ⁻¹,?_⟩
    have := congrArg (fun z => (γ⁻¹ • z).val) h
    simpa [smul_val] using this.symm
  · rintro ⟨γ,h⟩
    exact ⟨γ⁻¹,by apply Subtype.ext; change (γ⁻¹).val q.val = _; rw [←h]; exact γ.val.symm_apply_apply _⟩

theorem cls_move (γ : S.Δ) {p : Space} (h : upper p) :
    S.cls ⟨γ.val p,((S.lorentz _ γ.property).time _).mpr h⟩ = S.cls ⟨p,h⟩ := (S.cls_eq.mpr ⟨γ,rfl⟩).symm

def rep (x : S.Point) : Sky := Quotient.out x
theorem cls_rep (x : S.Point) : S.cls (S.rep x) = x := Quotient.out_eq x

/-- An orthonormal frame at each point. -/
def F (x : S.Point) : Lin := carryEquiv (S.rep x).property
theorem F_lorentz (x : S.Point) : Lorentz (S.F x) := carry_lorentz _
theorem F_base (x : S.Point) : S.F x Lifted.base = (S.rep x).val := carry_base
end SurfaceGroup

/-- Every nontrivial element is a translation, with length a multiple of a listed one.
Unlike `Geodesics`, the list may repeat. This is enough for the covering plane. -/
structure Loops (S : SurfaceGroup) (l : ℕ → ℝ) : Prop where
  positive : ∀ i, 0 < l i
  diagonal_exists : ∀ γ : S.Δ, γ ≠ 1 → ∃ (D : Lin) (i n : ℕ), Lorentz D ∧ 1 ≤ n ∧
    ∀ p, D (γ.val p) = boost (n*l i) (D p)

namespace Loops
variable {S : SurfaceGroup} {l : ℕ → ℝ} (G : Loops S l)

include G in
/-- The action is free. -/
theorem free (γ : S.Δ) {p : Space} (hp : upper p) (h : γ.val p = p) : γ = 1 := by
  by_contra bad
  obtain ⟨D,i,n,hD,hn,k⟩ := G.diagonal_exists γ bad
  have e := k p
  rw [h] at e
  have m : (0:ℝ) < n*l i := mul_pos (by exact_mod_cast hn) (G.positive i)
  exact boost_moves m.ne' ((hD.time p).mpr hp) e.symm

open Classical in
def diag (x : S.Point) (d : S.Δ) : Lin :=
  if h : d = 1 then S.F x else (S.F x).trans (G.diagonal_exists d h).choose

open Classical in
/-- The covering. -/
def cover : Cover l where
  Point := S.Point
  proj x p := if h : upper p then S.cls ⟨S.F x p,((S.F_lorentz x).time _).mpr h⟩ else x
  Deck := S.Δ
  act x d p := (S.F x).symm (d.val (S.F x p))
  diagonal x d p := G.diag x d p
  lorentz x d p q := by
    unfold diag; split
    · exact (S.F_lorentz x).inner _ _
    · rename_i h; exact ((S.F_lorentz x).trans (G.diagonal_exists d h).choose_spec.choose_spec.choose_spec.1).inner _ _
  positive x d p hp := by
    unfold diag; split
    · exact ((S.F_lorentz x).time _).mpr hp
    · rename_i h; exact (((S.F_lorentz x).trans (G.diagonal_exists d h).choose_spec.choose_spec.choose_spec.1).time _).mpr hp
  orbit x p q hp hq e := by
    rw [dif_pos hp,dif_pos hq] at e
    obtain ⟨γ,h⟩ := S.cls_eq.mp e
    exact ⟨γ,by rw [show γ.val (S.F x p) = S.F x q from h]; exact (S.F x).symm_apply_apply q⟩
  normal x d h := by
    have n : d ≠ 1 := by
      rintro rfl
      obtain ⟨p,hp⟩ := h
      exact hp ((S.F x).symm_apply_apply p)
    refine ⟨(G.diagonal_exists d n).choose_spec.choose,(G.diagonal_exists d n).choose_spec.choose_spec.choose,
      (G.diagonal_exists d n).choose_spec.choose_spec.choose_spec.2.1,fun p => ?_⟩
    rw [diag,dif_neg n]
    change (G.diagonal_exists d n).choose (S.F x ((S.F x).symm _)) = _
    rw [(S.F x).apply_symm_apply]
    exact (G.diagonal_exists d n).choose_spec.choose_spec.choose_spec.2.2 _

theorem proj_eq (x : S.Point) {p : Space} (h : upper p) :
    G.cover.proj x p = S.cls ⟨S.F x p,((S.F_lorentz x).time _).mpr h⟩ := dif_pos h

end Loops

/-- The primitive closed geodesics of the surface: every nontrivial element of
the group is conjugate to a power of exactly one listed element, each listed
element is a translation by its length along an axis and generates its
centralizer, and only finitely many lengths lie below any bound. -/
structure Geodesics (S : SurfaceGroup) (l : ℕ → ℝ) where
  axis : ℕ → S.Δ
  pose : ℕ → Lin
  posed : ∀ i, Lorentz (pose i)
  shift : ∀ i p, (axis i).val (pose i p) = pose i (boost (l i) p)
  positive : ∀ i, 0 < l i
  proper : ∀ b, {i | l i < b}.Finite
  powers : ∀ γ : S.Δ, γ ≠ 1 → ∃ (i : ℕ) (n : ℤ) (b : S.Δ), n ≠ 0 ∧ γ = b*axis i^n*b⁻¹
  centralizer : ∀ i (γ : S.Δ), γ*axis i = axis i*γ → ∃ n : ℤ, γ = axis i^n
  separate : ∀ i j (b : S.Δ) (e : ℤ), (e = 1 ∨ e = -1) → axis j = b*axis i^e*b⁻¹ → i = j

namespace Geodesics
variable {S : SurfaceGroup} {l : ℕ → ℝ} (G : Geodesics S l)

theorem shift_inv (i : ℕ) (p : Space) : ((G.axis i)⁻¹).val (G.pose i p) = G.pose i (boost (-l i) p) := by
  have h := G.shift i (boost (-l i) p)
  rw [boost_add,add_neg_cancel,boost_zero] at h
  rw [←h]; exact (G.axis i).val.symm_apply_apply _

theorem shift_pow (i : ℕ) (n : ℤ) (p : Space) : ((G.axis i)^n).val (G.pose i p) = G.pose i (boost (n*l i) p) := by
  induction n using Int.induction_on generalizing p with
  | hz => rw [zpow_zero,Int.cast_zero,zero_mul,boost_zero]; rfl
  | hp n ih =>
    rw [zpow_add_one]
    change ((G.axis i)^(n:ℤ)).val ((G.axis i).val _) = _
    rw [G.shift,ih,boost_add]; congr 2; push_cast; ring
  | hn n ih =>
    rw [zpow_sub_one]
    change ((G.axis i)^(-(n:ℤ))).val (((G.axis i)⁻¹).val _) = _
    rw [G.shift_inv,ih,boost_add]; congr 2; push_cast; ring

include G in
/-- A nontrivial element is a boost in suitable coordinates. -/
theorem diagonal_exists (γ : S.Δ) (h : γ ≠ 1) : ∃ (D : Lin) (i n : ℕ), Lorentz D ∧ 1 ≤ n ∧
    ∀ p, D (γ.val p) = boost (n*l i) (D p) := by
  obtain ⟨i,n,b,hn,e⟩ := G.powers γ h
  let P : Lin := (G.pose i).trans b.val
  have hP : Lorentz P := (G.posed i).trans (S.lorentz _ b.property)
  have k (p : Space) : P.symm (γ.val p) = boost (n*l i) (P.symm p) := by
    obtain ⟨q,rfl⟩ := P.surjective p
    rw [P.symm_apply_apply]
    apply P.injective
    rw [P.apply_symm_apply,e]
    change b.val (((G.axis i)^n).val (b.val.symm (b.val (G.pose i q)))) = b.val (G.pose i _)
    rw [b.val.symm_apply_apply,G.shift_pow]
  rcases lt_or_gt_of_ne hn with m|m
  · refine ⟨P.symm.trans flipLin,i,n.natAbs,hP.symm.trans flip_lorentz,by omega,fun p => ?_⟩
    change flipLin (P.symm _) = boost _ (flipLin (P.symm p))
    rw [k,←flip_boost]
    congr 2
    have : (n.natAbs:ℝ) = -(n:ℝ) := by
      rw [Nat.cast_natAbs,abs_of_neg m]; push_cast; ring
    rw [this]; ring
  · refine ⟨P.symm,i,n.natAbs,hP.symm,by omega,fun p => ?_⟩
    rw [k]
    have : (n.natAbs:ℝ) = (n:ℝ) := by rw [Nat.cast_natAbs,abs_of_pos m]
    rw [this]

include G in
/-- The list of closed geodesics gives the covering plane. -/
theorem loops : Loops S l := ⟨G.positive,G.diagonal_exists⟩
instance : CoeOut (Geodesics S l) (Loops S l) := ⟨fun G => G.loops⟩
include G in
theorem free (γ : S.Δ) {p : Space} (hp : upper p) (h : γ.val p = p) : γ = 1 := G.loops.free γ hp h
abbrev cover : Cover l := G.loops.cover
theorem proj_eq (x : S.Point) {p : Space} (h : upper p) :
    G.cover.proj x p = S.cls ⟨S.F x p,((S.F_lorentz x).time _).mpr h⟩ := G.loops.proj_eq x h

/-! ### The curves -/

theorem ray_upper (s : ℝ) : upper (ray s (1,0)) := valid (by norm_num [unit,Lifted.dot]) s

/-- A point of the lifted geodesic. -/
def lift (i : ℕ) (s : ℝ) : Sky := ⟨G.pose i (ray s (1,0)),((G.posed i).time _).mpr (ray_upper s)⟩
def path (i : ℕ) (s : ℝ) : S.Point := S.cls (G.lift i s)

theorem turn_exists (i : ℕ) (s : ℝ) : ∃ γ : S.Δ, γ.val (G.lift i s).val = (S.rep (G.path i s)).val :=
  S.cls_eq.mp (S.cls_rep _).symm

/-- The deck element that carries the lift to the chosen point of the fibre. -/
def turn (i : ℕ) (s : ℝ) : S.Δ := (G.turn_exists i s).choose
theorem turn_spec (i : ℕ) (s : ℝ) : (G.turn i s).val (G.pose i (ray s (1,0))) = S.F (G.path i s) Lifted.base :=
  (G.turn_exists i s).choose_spec.trans (S.F_base _).symm

/-- The direction of the lift, as a vector of the frame. -/
def arrow (i : ℕ) (s : ℝ) : Space :=
  (S.F (G.path i s)).symm ((G.turn i s).val (G.pose i (sinh s,cosh s,0)))
def tangent (i : ℕ) (s : ℝ) : V := (G.arrow i s).2

theorem arrow_level (i : ℕ) (s : ℝ) : G.arrow i s = (0,G.tangent i s) := by
  have hF := S.F_lorentz (G.path i s)
  have h : lor (G.arrow i s) Lifted.base = 0 := by
    rw [←hF.inner,arrow,(S.F _).apply_symm_apply,←G.turn_spec,(S.lorentz _ (G.turn i s).property).inner,(G.posed i).inner]
    simp [lor,Lifted.dot,ray]; ring
  have k : (G.arrow i s).1 = 0 := by simpa [lor,Lifted.dot,Lifted.base] using h
  exact Prod.ext k rfl

theorem tangent_unit (i : ℕ) (s : ℝ) : unit (G.tangent i s) := by
  have hF := S.F_lorentz (G.path i s)
  have h : lor (G.arrow i s) (G.arrow i s) = -1 := by
    rw [←hF.inner,arrow,(S.F _).apply_symm_apply,(S.lorentz _ (G.turn i s).property).inner,(G.posed i).inner]
    simp only [lor,Lifted.dot]; linear_combination -cosh_sq_sub_sinh_sq s
  rw [G.arrow_level] at h
  simp only [lor] at h
  unfold unit; linarith

/-- The geodesic in the frame at one of its points. -/
theorem line_eq (i : ℕ) (s t : ℝ) : S.F (G.path i s) (ray t (G.tangent i s)) =
    (G.turn i s).val (G.pose i (ray (s+t) (1,0))) := by
  have e : ray t (G.tangent i s) = cosh t • Lifted.base+sinh t • G.arrow i s := by
    rw [G.arrow_level]; ext <;> simp [ray,Lifted.base]
  have f : ray (s+t) (1,0) = cosh t • ray s (1,0)+sinh t • ((sinh s,cosh s,0) : Space) := by
    ext <;> simp [ray,cosh_add,sinh_add] <;> ring
  rw [e,f,map_add,map_smul,map_smul,map_add,map_smul,map_smul,map_add,map_smul,map_smul,←G.turn_spec,arrow,
    (S.F _).apply_symm_apply]

/-- The translation along the geodesic through the chosen point of the fibre. -/
def drive (i : ℕ) (s : ℝ) : S.Δ := G.turn i s*G.axis i*(G.turn i s)⁻¹

theorem drive_pow (i : ℕ) (s : ℝ) (n : ℤ) (t : ℝ) : ((G.drive i s)^n).val (S.F (G.path i s) (ray t (G.tangent i s))) =
    S.F (G.path i s) (ray (t+n*l i) (G.tangent i s)) := by
  rw [drive,conj_zpow,G.line_eq,G.line_eq]
  change (G.turn i s).val (((G.axis i)^n).val ((G.turn i s).val.symm ((G.turn i s).val _))) = _
  rw [(G.turn i s).val.symm_apply_apply,G.shift_pow,boost_ray]
  congr 3; ring

theorem ray_inj {v : V} (h : unit v) {s t : ℝ} (e : ray s v = ray t v) : s = t := by
  have a : sinh s*v.1 = sinh t*v.1 := congrArg (fun x => x.2.1) e
  have b : sinh s*v.2 = sinh t*v.2 := congrArg (fun x => x.2.2) e
  apply sinh_injective
  unfold unit Lifted.dot at h
  linear_combination v.1*a+v.2*b-(sinh s-sinh t)*h

theorem commute_power (i : ℕ) (s : ℝ) (γ : S.Δ) (h : γ*G.drive i s = G.drive i s*γ) :
    ∃ n : ℤ, γ = (G.drive i s)^n := by
  obtain ⟨n,hn⟩ := G.centralizer i ((G.turn i s)⁻¹*γ*G.turn i s) (by
    have k := congrArg (fun z => (G.turn i s)⁻¹*z*G.turn i s) h
    simp only [drive] at k
    simp only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] at k ⊢
    exact k)
  exact ⟨n,by rw [drive,conj_zpow,←hn]; group⟩

/-- Different geodesics cross transversally. -/
theorem transverse (i j : ℕ) (n : i ≠ j) (s r : ℝ) (e : G.path i s = G.path j r) :
    Lifted.det (G.tangent i s) (G.tangent j r) ≠ 0 := by
  intro d
  apply n
  have hv := G.tangent_unit i s
  have hw := G.tangent_unit j r
  obtain ⟨σ,hσ,hs⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ t, ray t (G.tangent j r) = ray (σ*t) (G.tangent i s) := by
    generalize G.tangent i s = v at *
    generalize G.tangent j r = w at *
    obtain ⟨a,b⟩ := v
    obtain ⟨x,y⟩ := w
    simp only [unit,Lifted.dot,Lifted.det] at *
    have q : (a*x+b*y)^2 = 1 := by linear_combination hv*(x^2+y^2)+hw-(a*y-b*x)*d
    have X : x = (a*x+b*y)*a := by linear_combination -x*hv-b*d
    have Y : y = (a*x+b*y)*b := by linear_combination -y*hv+a*d
    rcases (sq_eq_sq_iff_eq_or_eq_neg (b := (1:ℝ))).mp (by rw [q]; norm_num) with h|h
    · refine ⟨1,.inl rfl,fun t => ?_⟩
      rw [h,one_mul] at X Y; subst X; subst Y; simp
    · refine ⟨-1,.inr rfl,fun t => ?_⟩
      rw [h] at X Y
      ext <;> simp [ray,X,Y]
  have hB (m : ℤ) (t : ℝ) : ((G.drive j r)^m).val (S.F (G.path i s) (ray t (G.tangent i s))) =
      S.F (G.path i s) (ray (t+σ*(m*l j)) (G.tangent i s)) := by
    have k := G.drive_pow j r m (σ*t)
    have sq : (σ:ℝ)*σ = 1 := by rcases hσ with h|h <;> simp [h]
    rw [hs,hs,←e,←mul_assoc,sq,one_mul,mul_add,←mul_assoc,sq,one_mul] at k
    exact k
  have hA := G.drive_pow i s
  have comm : G.drive j r*G.drive i s = G.drive i s*G.drive j r := by
    have h : (G.drive i s*G.drive j r)⁻¹*(G.drive j r*G.drive i s) = 1 := by
      apply G.free _ (p := S.F (G.path i s) (ray 0 (G.tangent i s))) (((S.F_lorentz _).time _).mpr (valid hv 0))
      have a1 := hA 1; have b1 := hB 1
      rw [zpow_one] at a1 b1
      change (G.drive i s*G.drive j r).val.symm ((G.drive j r).val ((G.drive i s).val _)) = _
      apply (G.drive i s*G.drive j r).val.injective
      rw [(G.drive i s*G.drive j r).val.apply_symm_apply]
      change _ = (G.drive i s).val ((G.drive j r).val _)
      rw [a1,b1,b1,a1]; congr 2; ring
    exact (inv_mul_eq_one.mp h).symm
  obtain ⟨m,hm⟩ := G.commute_power i s _ comm
  obtain ⟨k,hk⟩ := G.commute_power j r _ comm.symm
  have l1 : (σ:ℝ)*l j = m*l i := by
    have a := hA m 0
    rw [←hm] at a
    have b := hB 1 0
    rw [zpow_one,a] at b
    have := ray_inj hv ((S.F _).injective b)
    push_cast at this; linarith
  have l2 : l i = σ*(k*l j) := by
    have a := hB k 0
    rw [←hk] at a
    have b := hA 1 0
    rw [zpow_one,a] at b
    have := ray_inj hv ((S.F _).injective b)
    push_cast at this; linarith
  have mk : (m*k : ℤ) = 1 := by
    have sq : (σ:ℝ)*σ = 1 := by rcases hσ with h|h <;> simp [h]
    have h : ((m*k:ℤ):ℝ)*l i = l i := by
      push_cast
      calc _ = k*(m*l i) := by ring
        _ = k*(σ*l j) := by rw [l1]
        _ = σ*(k*l j) := by ring
        _ = _ := l2.symm
    have := mul_right_cancel₀ (G.positive i).ne' (h.trans (one_mul _).symm)
    exact_mod_cast this
  have um : m = 1 ∨ m = -1 := Int.isUnit_iff.mp (isUnit_of_mul_eq_one _ _ mk)
  refine G.separate i j ((G.turn j r)⁻¹*G.turn i s) m um ?_
  have := hm
  rw [drive,drive,conj_zpow] at this
  have t := congrArg (fun z => (G.turn j r)⁻¹*z*G.turn j r) this
  simp only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] at t
  rw [t]; group

/-- The closed geodesics as periodic curves on the surface. -/
def family : Family l where
  toCover := G.cover
  path := G.path
  positiveLength := G.positive
  primitive i s := by
    change S.cls _ = S.cls _
    apply Eq.symm
    apply S.cls_eq.mpr
    refine ⟨G.axis i,?_⟩
    change (G.axis i).val (G.pose i _) = G.pose i _
    rw [G.shift,boost_ray,add_comm]
  tangent := G.tangent
  speed := G.tangent_unit
  exponential i s t := by
    rw [G.proj_eq _ (valid (G.tangent_unit i s) t)]
    apply Eq.symm
    exact S.cls_eq.mpr ⟨G.turn i s,(G.line_eq i s t).symm⟩
  transverse := G.transverse
  proper := G.proper

theorem root_unique (i j : ℕ) (n m : ℤ) (b : S.Δ) (hn : n = 1 ∨ n = -1) (e : G.axis i^n = b*G.axis j^m*b⁻¹) :
    j = i := by
  have c : (b*G.axis j*b⁻¹)*G.axis i = G.axis i*(b*G.axis j*b⁻¹) := by
    have h : Commute (b*G.axis j*b⁻¹) (G.axis i^n) := by
      rw [e,←conj_zpow]; exact (Commute.refl _).zpow_right m
    rcases hn with rfl|rfl
    · simpa using h.eq
    · have := h.inv_right; simpa using this.eq
  obtain ⟨k,hk⟩ := G.centralizer i _ c
  have t : G.axis i^n = G.axis i^(k*m) := by rw [e,←conj_zpow,hk,zpow_mul]
  have q : (n:ℝ)*l i = ((k*m:ℤ):ℝ)*l i := by
    have h := congrArg (fun γ : S.Δ => γ.val (G.pose i (ray 0 (1,0)))) t
    simp only [G.shift_pow,boost_ray] at h
    have := ray_inj (by norm_num [unit,Lifted.dot]) ((G.pose i).injective h)
    linarith
  have r : n = k*m := by exact_mod_cast mul_right_cancel₀ (G.positive i).ne' q
  have uk : k = 1 ∨ k = -1 := by
    apply Int.isUnit_iff.mp
    rcases hn with rfl|rfl
    · exact isUnit_of_mul_eq_one _ _ r.symm
    · exact isUnit_of_mul_eq_one k (-m) (by linarith)
  have back : G.axis i = b*G.axis j^k*b⁻¹ := by
    rw [←conj_zpow,hk,←zpow_mul]
    rcases uk with rfl|rfl <;> simp
  exact G.separate j i b k uk back
end Geodesics

/-- The abelianization of the group, with Poincaré duality: the intersection
form of two closed geodesics is the signed number of their crossings. -/
structure Homology {S : SurfaceGroup} {l : ℕ → ℝ} (G : Geodesics S l) where
  H : S.Δ →* Multiplicative Coordinates
  poincare : ∀ i j, (∑ p ∈ G.family.pairs i j, G.family.sign i j p) =
    intersection (H (G.axis i)).toAdd (H (G.axis j)).toAdd

namespace Homology
variable {S : SurfaceGroup} {l : ℕ → ℝ} {G : Geodesics S l} (H : Homology G)

def cycles : Cycles l where
  toFamily := G.family
  v i := (H.H (G.axis i)).toAdd
  poincare := H.poincare

open Classical in
def deck : Pants.Weave.Deck H.cycles.surface where
  Γ := S.Δ
  H := H.H
  axis i := G.drive i 0
  axial i := by
    change (H.H (G.turn i 0*G.axis i*(G.turn i 0)⁻¹)).toAdd = (H.H (G.axis i)).toAdd
    congr 1
    rw [map_mul,map_mul,mul_right_comm,map_inv,mul_inv_cancel,one_mul]
  root γ := if h : γ = 1 then 0 else (G.powers γ h).choose
  laps γ := if h : γ = 1 then 0 else (G.powers γ h).choose_spec.choose
  length γ := (((if h : γ = 1 then 0 else (G.powers γ h).choose_spec.choose : ℤ)).natAbs:ℝ)*
    l (if h : γ = 1 then 0 else (G.powers γ h).choose)
  power γ := by
    by_cases h : γ = 1
    · exact ⟨1,by simp [h]⟩
    · simp only [dif_neg h]
      obtain ⟨b,_,e⟩ := (G.powers γ h).choose_spec.choose_spec
      refine ⟨b*(G.turn (G.powers γ h).choose 0)⁻¹,?_⟩
      rw [Geodesics.drive,conj_zpow]
      refine e.trans ?_
      group
  period γ := rfl
  primitive n b e he := by
    have hn : b*G.drive n 0^e*b⁻¹ ≠ 1 := by
      intro h
      have k : G.axis n^e = 1 := by
        have : G.drive n 0^e = 1 := by
          have := congrArg (fun z => b⁻¹*z*b) h
          simpa [mul_assoc] using this
        rw [Geodesics.drive,conj_zpow] at this
        have := congrArg (fun z => (G.turn n 0)⁻¹*z*G.turn n 0) this
        simpa [mul_assoc] using this
      have p := G.shift_pow n e (ray 0 (1,0))
      rw [k] at p
      have m : (e:ℝ)*l n ≠ 0 := mul_ne_zero (by rcases he with rfl|rfl <;> norm_num) (G.positive n).ne'
      exact boost_moves m (Geodesics.ray_upper 0) ((G.pose n).injective p).symm
    simp only [dif_neg hn]
    obtain ⟨d,_,k⟩ := (G.powers _ hn).choose_spec.choose_spec
    refine G.root_unique n _ e (G.powers _ hn).choose_spec.choose ((b*G.turn n 0)⁻¹*d) he ?_
    change b*(G.turn n 0*G.axis n*(G.turn n 0)⁻¹)^e*b⁻¹ = _ at k
    rw [conj_zpow] at k
    have := congrArg (fun z => (b*G.turn n 0)⁻¹*z*(b*G.turn n 0)) k
    simp only [mul_assoc,mul_inv_rev,inv_mul_cancel_left,inv_mul_cancel,mul_one] at this
    simp only [mul_assoc,mul_inv_rev,inv_inv]
    exact this

/-- The origin of the covering plane. -/
def origin (S : SurfaceGroup) : S.Point := S.cls ⟨Lifted.base,baseOk⟩

def anchor : Anchored H.deck where
  origin := origin S
  identify := Equiv.refl _
  compose u v p := by
    change (S.F _).symm (u.val (v.val (S.F _ p))) = (S.F _).symm (u.val (S.F _ ((S.F _).symm (v.val (S.F _ p)))))
    rw [(S.F _).apply_symm_apply]
  identity p := (S.F _).symm_apply_apply p
  faithful u v h := by
    apply Subtype.ext
    apply ContinuousLinearEquiv.ext
    funext p
    have k := h ((S.F (origin S)).symm p)
    change (S.F _).symm (u.val (S.F _ ((S.F _).symm p))) = (S.F _).symm (v.val (S.F _ ((S.F _).symm p))) at k
    rw [(S.F _).apply_symm_apply] at k
    exact (S.F _).symm.injective k
  center x := by
    refine (G.proj_eq x baseOk).trans (Eq.trans ?_ (S.cls_rep x))
    exact congrArg S.cls (Subtype.ext (S.F_base x))
  frame x p := (S.F (origin S)).symm (S.F x p)
  plane x p h := ((S.F_lorentz _).symm.time _).mpr (((S.F_lorentz x).time _).mpr h)
  project x p h := by
    refine (G.proj_eq _ (((S.F_lorentz _).symm.time _).mpr (((S.F_lorentz x).time _).mpr h))).trans
      (Eq.trans ?_ (G.proj_eq x h).symm)
    exact congrArg S.cls (Subtype.ext ((S.F _).apply_symm_apply _))
  axial i r := by
    have h := G.drive_pow i 0 1 r
    rw [zpow_one,Int.cast_one,one_mul] at h
    change (S.F _).symm ((G.drive i 0).val (S.F _ ((S.F _).symm (S.F (G.path i 0) (ray r (G.tangent i 0)))))) = _
    rw [(S.F _).apply_symm_apply,h]; rfl

def frames : Frames H.anchor where
  F x := motionOf ((S.F_lorentz x).trans (S.F_lorentz (origin S)).symm)
  T γ := motionOf (((S.F_lorentz (origin S)).trans (S.lorentz _ γ.property)).trans (S.F_lorentz (origin S)).symm)
  frame _ _ := rfl
  act _ _ := rfl
  over γ p h := by
    have k : upper ((S.F (origin S)).symm (γ.val (S.F (origin S) p))) :=
      ((S.F_lorentz _).symm.time _).mpr (((S.lorentz _ γ.property).time _).mpr (((S.F_lorentz _).time _).mpr h))
    refine (G.proj_eq _ k).trans (Eq.trans ?_ (G.proj_eq _ h).symm)
    refine Eq.trans ?_ (S.cls_move γ (((S.F_lorentz _).time _).mpr h))
    exact congrArg S.cls (Subtype.ext ((S.F _).apply_symm_apply _))

/-- The quotient topology. -/
def topology (proper : ∀ K J : Set Sky, IsCompact K → IsCompact J → {γ : S.Δ | ((γ • ·) '' K) ∩ J ≠ ∅}.Finite) :
    TopologyOn H.anchor :=
  letI : TopologicalSpace S.Point := inferInstanceAs (TopologicalSpace (Quotient (MulAction.orbitRel S.Δ Sky)))
  haveI : ContinuousConstSMul S.Δ Sky := ⟨fun γ => (γ.val.continuous.comp continuous_subtype_val).subtype_mk _⟩
  haveI : ProperlyDiscontinuousSMul S.Δ Sky := ⟨fun {K J} hK hJ => proper K J hK hJ⟩
  haveI : LocallyCompactSpace Sky := by
    have c : IsClosed {p : Space | upper p} := by
      have e : {p : Space | upper p} = {p : Space | lor p p = 1} ∩ {p | 0 ≤ p.1} := by
        ext p
        refine ⟨fun h => ⟨h.1,h.2.le⟩,fun h => ⟨h.1,lt_of_le_of_ne h.2 fun z => ?_⟩⟩
        have := h.1
        simp only [mem_setOf_eq,lor,Lifted.dot,←z] at this
        nlinarith [sq_nonneg p.2.1,sq_nonneg p.2.2]
      rw [e]
      exact (isClosed_eq (by unfold lor Lifted.dot; fun_prop) continuous_const).inter (isClosed_le continuous_const continuous_fst)
    exact c.locallyCompactSpace
  haveI : T2Space S.Point := t2Space_of_properlyDiscontinuousSMul_of_t2Space
  have q : Continuous S.cls := continuous_quotient_mk'
  let f : Space → S.Point := G.cover.proj (origin S)
  have e : Set.restrict {p | upper p} f =
      fun p => S.cls ⟨S.F (origin S) p.val,((S.F_lorentz _).time _).mpr p.property⟩ :=
    funext fun p => G.proj_eq _ p.property
  have c : ContinuousOn f {p | upper p} := by
    rw [continuousOn_iff_continuous_restrict,e]
    exact q.comp (((S.F _).continuous.comp continuous_subtype_val).subtype_mk _)
  @TopologyOn.mk _ _ _ _ (inferInstanceAs (TopologicalSpace S.Point)) (inferInstanceAs (T2Space S.Point)) c
end Homology

#print axioms Geodesics.family
#print axioms Homology.frames
#print axioms Homology.topology
end
end Klein.Fuchs
