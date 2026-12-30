import NBracket
import FHRows
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # The crossing equations
The equations of Kravchuk, Mazáč and Pal for three holomorphic one-forms, derived from
the operators on the frame bundle and the spectral theorem on the surface. -/
namespace Klein.Bracket
open Finset Quad MeasureTheory KMP Moments
open scoped InnerProductSpace ComplexConjugate ComplexOrder
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

/-! ### The polynomials -/
def lead (p : Poly) : ℤ := p.headD 0

theorem ev_zero {p : Poly} (h : p.all (· == 0) = true) (x : ℝ) : ev p x = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.all_cons,Bool.and_eq_true,beq_iff_eq] at h
    rw [ev,ih h.2,h.1]; simp

theorem agree : ∀ i : Fin 20, 0 < lead (Operators.poly i) ∧ 0 < lead (coefficients i) ∧
    (plus (sc (lead (Operators.poly i)) (coefficients i)) (sc (-lead (coefficients i)) (Operators.poly i))).all (· == 0) = true := by
  decide +kernel

/-- The bracket polynomial is a positive multiple of the extraction polynomial. -/
theorem poly_extraction {i : ℕ} (hi : i < 20) : ∃ k : ℝ, 0 < k ∧ ∀ x, ev (Operators.poly i) x = k*extraction i x := by
  obtain ⟨a,b,c⟩ := agree ⟨i,hi⟩
  have a' : (0:ℝ) < lead (Operators.poly i) := by exact_mod_cast a
  have b' : (0:ℝ) < lead (coefficients i) := by exact_mod_cast b
  have d : (0:ℝ) < Moments.denominator := by norm_num [Moments.denominator]
  refine ⟨lead (Operators.poly i)*Moments.denominator/lead (coefficients i),by positivity,fun x => ?_⟩
  have e := ev_zero c x
  rw [evalPlus,evalSc,evalSc] at e
  rw [Basis.extraction_eq hi,F]
  push_cast at e
  field_simp
  linear_combination -(Moments.denominator:ℝ)*e

/-! ### The frame bundle -/

/-- Harmonic analysis on the frame bundle of a closed hyperbolic surface of genus three.
`smooth` is the algebra of smooth functions, with the raising, lowering and weight
operators of the group `PSL₂(ℝ)`. The functions of weight zero live on the surface, and
there `-lower ∘ raise` is the Laplacian. A function of weight one killed by `lower` is a
holomorphic one-form. The textbook facts are the relations of the Lie algebra, the
invariance of the measure, three orthonormal holomorphic forms, and an orthonormal
eigenbasis on the surface. -/
structure FrameBundle (lam : ℕ → ℝ) where
  Ω : Type
  [top : TopologicalSpace Ω]
  [compact : CompactSpace Ω]
  [meas : MeasurableSpace Ω]
  [opens : OpensMeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  smooth : StarSubalgebra ℂ C(Ω,ℂ)
  raise : Derivation ℂ smooth smooth
  lower : Derivation ℂ smooth smooth
  turn : Derivation ℂ smooth smooth
  star_raise : ∀ f, star (raise f) = lower (star f)
  star_turn : ∀ f, star (turn f) = -turn (star f)
  comm : ∀ f, lower (raise f) = raise (lower f)-(2:ℂ) • turn f
  weight : ∀ f, turn (raise f) = raise (turn f)+raise f
  invariant : ∀ f : smooth, ∫ x, (raise f).val x ∂μ = 0
  form : Fin 3 → smooth
  holomorphic : ∀ i, lower (form i) = 0
  weight_one : ∀ i, turn (form i) = form i
  orthonormal : ∀ i j, ∫ x, (form i).val x*conj ((form j).val x) ∂μ = if i = j then 1 else 0
  mode : ℕ → Ω → ℝ
  modes : ∀ n, ∃ f : smooth, (∀ x, f.val x = mode n x) ∧ turn f = 0 ∧ lower (raise f) = -((lam n:ℂ) • f)
  /-- Parseval's identity on the surface. The constant function is not among the `mode n`. -/
  complete : ∀ f g : smooth, turn f = 0 → turn g = 0 →
    HasSum (fun n => (∫ x, f.val x*(mode n x:ℂ) ∂μ)*∫ x, g.val x*(mode n x:ℂ) ∂μ)
      ((∫ x, f.val x*g.val x ∂μ)-(∫ x, f.val x ∂μ)*∫ x, g.val x ∂μ)

attribute [instance] FrameBundle.top FrameBundle.compact FrameBundle.meas FrameBundle.opens FrameBundle.prob

namespace FrameBundle
variable {lam : ℕ → ℝ} (B : FrameBundle lam)

theorem int (f : C(B.Ω,ℂ)) : Integrable f B.μ := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def integral : B.smooth →ₗ[ℂ] ℂ where
  toFun f := ∫ x, f.val x ∂B.μ
  map_add' f g := integral_add (B.int f.val) (B.int g.val)
  map_smul' c _ := integral_const_mul c _

theorem integral_star (f : B.smooth) : B.integral (star f) = conj (B.integral f) := integral_conj

def ops : Operators B.smooth where
  R := B.raise
  L := B.lower
  H := B.turn
  I := B.integral
  star_R := B.star_raise
  star_H := B.star_turn
  comm := B.comm
  weight := B.weight
  int_R := B.invariant
  int_L f := by
    have := B.star_raise (star f)
    rw [star_star] at this
    rw [←this,integral_star]
    exact (congrArg conj (B.invariant (star f))).trans (map_zero _)

theorem positive (f : B.smooth) : 0 ≤ B.integral (f*star f) := by
  have e : B.integral (f*star f) = ((∫ x, ‖f.val x‖^2 ∂B.μ : ℝ):ℂ) := by
    refine Eq.trans ?_ (integral_ofReal (𝕜 := ℂ))
    refine integral_congr_ae (.of_forall fun x => ?_)
    change f.val x*conj (f.val x) = _
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]; rfl
  rw [e]
  exact_mod_cast integral_nonneg fun x => sq_nonneg _

/-- The sections of a basis. -/
def field (b : Basis3) (j : Fin 3) : B.smooth := ∑ a, (b j a) • B.form a

theorem field_low (b : Basis3) (j : Fin 3) : B.ops.Low (B.field b j) := by
  constructor
  · change B.lower _ = 0
    unfold field
    rw [map_sum]
    exact sum_eq_zero fun a _ => by rw [Operators.dsmul,B.holomorphic,smul_zero]
  · change B.turn _ = _
    unfold field
    rw [map_sum]
    exact sum_congr rfl fun a _ => by rw [Operators.dsmul,B.weight_one]

theorem field_val (b : Basis3) (j : Fin 3) (x : B.Ω) : (B.field b j).val x = ∑ a, b j a*(B.form a).val x := by
  unfold field
  rw [AddSubmonoidClass.coe_finset_sum,ContinuousMap.coe_sum,Finset.sum_apply]
  rfl

def fields : Fields where
  Ω := B.Ω
  μ := B.μ
  u x := (WithLp.equiv 2 (Fin 3 → ℂ)).symm fun a => conj ((B.form a).val x)
  φ := B.mode
  forms := (PiLp.continuous_equiv_symm 2 fun _ => ℂ).comp (continuous_pi fun a => Complex.continuous_conj.comp (B.form a).val.continuous)
  modes n := by
    obtain ⟨f,h,_⟩ := B.modes n
    have : B.mode n = fun x => (f.val x).re := funext fun x => by rw [h]; rfl
    rw [this]; exact Complex.continuous_re.comp f.val.continuous
  normalize v w := by
    have e (x : B.Ω) (v : U) : ⟪(WithLp.equiv 2 (Fin 3 → ℂ)).symm (fun a => conj ((B.form a).val x)),v⟫_ℂ = ∑ a, v a*(B.form a).val x := by
      rw [PiLp.inner_apply]
      refine sum_congr rfl fun a _ => ?_
      simp [mul_comm]
    have k (x : B.Ω) : (∑ a, v a*(B.form a).val x)*conj (∑ a, w a*(B.form a).val x) =
        ∑ a, ∑ c, (v a*conj (w c))*((B.form a).val x*conj ((B.form c).val x)) := by
      rw [map_sum,sum_mul_sum]
      refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
      rw [map_mul]; ring
    simp only [e,k]
    have ii (a c : Fin 3) : Integrable (fun x => (v a*conj (w c))*((B.form a).val x*conj ((B.form c).val x))) B.μ :=
      (B.int ((B.form a).val*star (B.form c).val)).const_mul _
    rw [integral_finset_sum _ fun a _ => integrable_finset_sum _ fun c _ => ii a c]
    simp only [integral_finset_sum _ fun c _ => ii _ c,integral_const_mul,B.orthonormal]
    rw [PiLp.inner_apply]
    refine sum_congr rfl fun a _ => ?_
    simp [mul_comm]

theorem section_field (b : Basis3) (j : Fin 3) (x : B.Ω) : B.fields.sectionValue b j x = (B.field b j).val x := by
  rw [field_val]
  change ⟪(WithLp.equiv 2 (Fin 3 → ℂ)).symm (fun a => conj ((B.form a).val x)),b j⟫_ℂ = _
  rw [PiLp.inner_apply]
  refine sum_congr rfl fun a _ => ?_
  simp [mul_comm]

theorem mode_exists (n : ℕ) : ∃ f : B.smooth, (∀ x, f.val x = B.mode n x) ∧ B.ops.Mode f (lam n) := by
  obtain ⟨f,a,b,c⟩ := B.modes n
  exact ⟨f,a,b,c⟩

/-! ### The packets -/

/-- Inner products of the brackets of the sections. -/
def gram (b : Basis3) (i : ℕ) (p q : Fin 3 × Fin 3) : ℂ :=
  B.integral (B.ops.high i (B.field b p.1) (B.field b p.2)*star (B.ops.high i (B.field b q.1) (B.field b q.2)))

theorem gram_positive (b : Basis3) (i : ℕ) : (Matrix.of (B.gram b i)).PosSemidef := by
  constructor
  · ext p q
    change conj (B.gram b i q p) = B.gram b i p q
    unfold gram
    rw [←integral_star,star_mul',star_star,mul_comm]
  · intro x
    let g : B.smooth := ∑ p, conj (x p) • B.ops.high i (B.field b p.1) (B.field b p.2)
    have e : dotProduct (star x) (Matrix.mulVec (Matrix.of (B.gram b i)) x) = B.integral (g*star g) := by
      simp only [g]
      rw [star_sum,sum_mul_sum,map_sum]
      simp only [map_sum,dotProduct,Matrix.mulVec,mul_sum]
      refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
      rw [star_smul,smul_mul_smul_comm,map_smul]
      simp only [Matrix.of_apply,gram,Pi.star_apply,RCLike.star_def,Complex.conj_conj,smul_eq_mul]
      ring
    rw [e]; exact B.positive g

theorem packet_exists (b : Basis3) (i : ℕ) {k : ℝ} (hk : 0 < k) : ∃ P : Packet i, ∀ j m l r, P.product j m l r = (k:ℂ)⁻¹*B.gram b i (j,m) (r,l) := by
  obtain ⟨M,hM⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp (B.gram_positive b i)
  have e (p q : Fin 3 × Fin 3) : B.gram b i p q = ∑ c, conj (M c p)*M c q := congrFun (congrFun hM p) q
  let ε := Fintype.equivFin (Fin 3 × Fin 3)
  let s : ℂ := (-1)^i
  have ss : s*s = 1 := by simp only [s]; rw [←pow_add,←two_mul,pow_mul]; simp
  have cs : conj s = s := by simp [s]
  have swap1 (j m : Fin 3) (q) : B.gram b i (m,j) q = s*B.gram b i (j,m) q := by
    unfold gram
    rw [Operators.high_swap,smul_mul_assoc,map_smul]; rfl
  have swap2 (j m : Fin 3) (q) : B.gram b i q (m,j) = s*B.gram b i q (j,m) := by
    unfold gram
    rw [Operators.high_swap (F := B.ops) i (B.field b j) (B.field b m),star_smul,mul_smul_comm,map_smul]
    change conj s*_ = _
    rw [cs]
  let t : ℂ := ((√k)⁻¹:ℝ)
  have tt : t*conj t = (k:ℂ)⁻¹ := by
    simp only [t]
    rw [Complex.conj_ofReal,←Complex.ofReal_mul,←mul_inv,Real.mul_self_sqrt hk.le]; simp
  refine ⟨⟨_,fun j m a => t*((conj (M (ε.symm a) (j,m))+s*conj (M (ε.symm a) (m,j)))/2),fun j m a => ?_⟩,fun j m l r => ?_⟩
  · rw [pow_add]
    change _ = s*(-1)^2*_
    linear_combination (-t*conj (M (ε.symm a) (m,j))/2)*ss
  · unfold Packet.product
    simp only
    rw [ε.symm.sum_comp (fun a => t*((conj (M a (j,m))+s*conj (M a (m,j)))/2)*conj (t*((conj (M a (r,l))+s*conj (M a (l,r)))/2)))]
    have x : ∀ a, t*((conj (M a (j,m))+s*conj (M a (m,j)))/2)*conj (t*((conj (M a (r,l))+s*conj (M a (l,r)))/2)) =
        (k:ℂ)⁻¹/4*(conj (M a (j,m))*M a (r,l)+s*(conj (M a (m,j))*M a (r,l))+s*(conj (M a (j,m))*M a (l,r))+conj (M a (m,j))*M a (l,r)) := by
      intro a
      simp only [map_mul,map_add,map_div₀,Complex.conj_conj,cs,map_ofNat]
      linear_combination ((conj (M a (j,m))+s*conj (M a (m,j)))/2*((M a (r,l)+s*M a (l,r))/2))*tt+
        ((k:ℂ)⁻¹/4*(conj (M a (m,j))*M a (l,r)))*ss
    simp only [x]
    rw [←mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←e,←e,←e,←e,swap1 j m,swap2 r l,swap1 j m,swap2 r l]
    linear_combination ((k:ℂ)⁻¹/4*B.gram b i (j,m) (r,l)*3)*ss

theorem gram_sum (b : Basis3) {i : ℕ} (j m l r : Fin 3) :
    HasSum (fun n => (ev (Operators.poly i) (lam n):ℂ)*(B.fields.c b n j r*B.fields.c b n m l))
      (B.gram b i (j,m) (r,l)-(ev (Operators.poly i) 0:ℂ)*(B.fields.c₀ b j r*B.fields.c₀ b m l)) := by
  have hj := B.field_low b j
  have hm := B.field_low b m
  have hr := (B.field_low b r).star
  have hl := (B.field_low b l).star
  let f := B.field b j*star (B.field b r)
  let g := B.ops.paired i (B.field b m) (star (B.field b l))
  have hf : B.turn f = 0 := by
    change B.turn _ = 0
    rw [Derivation.leibniz,show B.turn (B.field b j) = _ from hj.one,show B.turn (star (B.field b r)) = _ from hr.one]
    simp only [smul_eq_mul]; ring
  have hg : B.turn g = 0 := Operators.paired_flat hm hl i
  have h := B.complete f g hf hg
  have e1 : B.integral (f*g) = B.gram b i (j,m) (r,l) := by
    unfold gram
    rw [Operators.star_high]
    exact (Operators.inner_bracket hj hr hl i).symm
  have c0 (p q : Fin 3) : B.fields.c₀ b p q = B.integral (B.field b p*star (B.field b q)) := by
    unfold Fields.c₀
    simp only [section_field]; rfl
  have cn (n : ℕ) (φ : B.smooth) (hφ : ∀ x, φ.val x = B.mode n x) (p q : Fin 3) :
      B.fields.c b n p q = B.integral (B.field b p*star (B.field b q)*φ) := by
    unfold Fields.c
    simp only [section_field]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change _ = (B.field b p).val x*conj ((B.field b q).val x)*φ.val x
    rw [hφ]; rfl
  have g0 : B.integral g = (ev (Operators.poly i) 0:ℂ)*B.fields.c₀ b m l := by
    have := Operators.paired_eq (F := B.ops) (x := 0) hm hl (by simpa using Operators.one_mode) i
    rw [mul_one,mul_one] at this
    rw [c0]; exact this
  have fz : B.integral f = B.fields.c₀ b j r := (c0 j r).symm
  convert h using 1
  · funext n
    obtain ⟨φ,hφ,mφ⟩ := B.mode_exists n
    have a := Operators.paired_eq (F := B.ops) hm hl mφ i
    rw [cn n φ hφ,cn n φ hφ]
    have x1 : ∫ x, f.val x*(B.mode n x:ℂ) ∂B.μ = B.integral (f*φ) :=
      integral_congr_ae (.of_forall fun x => by change _ = f.val x*φ.val x; rw [hφ])
    have x2 : ∫ x, g.val x*(B.mode n x:ℂ) ∂B.μ = B.integral (g*φ) :=
      integral_congr_ae (.of_forall fun x => by change _ = g.val x*φ.val x; rw [hφ])
    rw [x1,x2]
    change _ = _*B.ops.I (g*φ)
    rw [a]
    change _ = B.integral (B.field b j*star (B.field b r)*φ)*(_*B.integral (B.field b m*star (B.field b l)*φ))
    ring
  · change _ = B.integral (f*g)-B.integral f*B.integral g
    rw [e1,fz,g0]; ring

/-- The crossing equations. -/
theorem equations_exist (b : Basis3) : Nonempty (Equations lam B.fields b) := by
  have key (i : ℕ) : ∃ P : Packet i, i < 20 → ∀ j m l r : Fin 3,
      HasSum (fun n => (extraction i (lam n):ℂ)*(B.fields.c b n j r*B.fields.c b n m l))
        (P.product j m l r-(extraction i 0:ℂ)*(B.fields.c₀ b j r*B.fields.c₀ b m l)) := by
    by_cases hi : i < 20
    swap
    · obtain ⟨P,_⟩ := B.packet_exists b i one_pos
      exact ⟨P,fun h => absurd h hi⟩
    obtain ⟨k,hk,e⟩ := poly_extraction hi
    obtain ⟨P,hP⟩ := B.packet_exists b i hk
    refine ⟨P,fun _ j m l r => ?_⟩
    have h := (B.gram_sum b (i := i) j m l r).mul_left (k:ℂ)⁻¹
    have kn : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [hP]
    convert h using 1
    · funext n; rw [e]; push_cast; field_simp; ring
    · rw [e]; push_cast; field_simp; ring
  choose P hP using key
  refine ⟨⟨P,fun m hm j k l r => ?_⟩⟩
  have h := hasSum_sum (s := range (m+1)) fun i hi =>
    (hP i (lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hi)) hm) j k l r).mul_left (discrete m i:ℂ)
  convert h using 1
  · funext n
    rw [Check.triangular hm,Complex.ofReal_sum,sum_mul]
    simp only [Complex.ofReal_mul,mul_assoc]
  · rw [Check.triangular hm,Complex.ofReal_sum,sum_mul,←sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    push_cast; ring

/-- The crossing equations in the form used by the estimates. -/
def crossing : HermitianCrossing lam :=
  ⟨B.fields.q,B.fields.E,system,fun b => (B.equations_exist b).some.matrix⟩

#print axioms crossing
end FrameBundle
end
end Klein.Bracket

namespace Klein
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
variable {lam l : ℕ → ℝ}

/-- The three rows of the trace formula, from the crossing equations in the form used by
the estimates. -/
def rows_of_crossing (ordered : Monotone lam) (sorted : Monotone l)
    (crossing : HermitianCrossing lam) (selberg : StandardTrace lam l)
    (sys : ∀ i, 3.92932 < l i) (h : G ≤ lam 0) : Rows l := by
  let last := selberg.length_unbounded (fun i => by linarith only [sys i]) 4.19
  let t : ShortTest lam l :=
    ⟨sorted, ordered, sys, max 19 last.choose, le_max_left _ _,
      last.choose_spec.trans (sorted (le_max_right _ _)), selberg.formula⟩
  let f := crossing.entries.crossing.frame ordered h selberg.spectral_unbounded
  exact rowsOfShort t (SpectralFrame.data ordered h f)

#print axioms rows_of_crossing
end
end Klein
