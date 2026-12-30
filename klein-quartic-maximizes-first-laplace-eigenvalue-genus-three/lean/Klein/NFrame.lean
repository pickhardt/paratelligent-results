import NWeak

/-! # The deformation data from one frame of quadratic differentials
Six holomorphic quadratic differentials, orthonormal for the Petersson product,
determine the harmonic frame. The gradient of a length is the vector of periods
of the frame along the curve. Its norm, its quadratic differential, its self
pairing, the frame along the curves and the equivariance under the 336
symmetries are proved. Wolpert's formula for the crossings is the only
statement about gradients that is assumed. -/
namespace Klein.Core.Cylinder
open MeasureTheory Real Finset Set Klein.Stability.Symmetry
open scoped ComplexConjugate UpperHalfPlane
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 35000

/-- Six quadratic differentials near a curve whose values form the given frame. -/
structure Frame {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L : ℝ} (u : Lift L μ)
    (row : Ω → SixVector) where
  ψ : Fin 6 → ℂ → ℂ
  hol : ∀ j, DifferentiableOn ℂ (ψ j) {z | 0 < z.im}
  weight : ∀ j, ∀ z : ℂ, 0 < z.im → ψ j ((Real.exp L : ℂ)*z)*(Real.exp L : ℂ)^2 = ψ j z
  energy : ∀ (z : ℍ) x, ‖∑ j, ψ j z*x j‖^2*z.im^4 = ‖evaluate (row (u.proj z)) x‖^2

namespace Frame
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {L : ℝ} {u : Lift L μ}
  {row : Ω → SixVector} (a : Frame u row)

def form (x : SixVector) : Quadratic u (fun p => ‖evaluate (row p) x‖^2) where
  φ z := ∑ j, a.ψ j z*x j
  hol := by
    have h := DifferentiableOn.sum (u := univ) fun j _ => (a.hol j).mul_const (x j)
    refine h.congr fun z _ => ?_
    simp only [Finset.sum_apply]
  weight z hz := by
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by rw [←a.weight j z hz]; ring
  energy z := a.energy z x

/-- The j-th differential along the axis, as a function of arclength. -/
def axis (s : ℝ) (j : Fin 6) : ℂ := (point s 0 : ℂ)^2*a.ψ j (point s 0)
def along (s : ℝ) (x : SixVector) : ℂ := evaluate (a.axis s) x

theorem along_form (s : ℝ) (x : SixVector) :
    a.along s x = (point s 0 : ℂ)^2*(a.form x).φ (point s 0) := by
  simp only [along,evaluate,axis,form,mul_sum,mul_assoc]

theorem axis_continuous (j : Fin 6) : Continuous (fun s => a.axis s j) := by
  have c : Continuous (fun s : ℝ => (point s 0 : ℂ)) :=
    UpperHalfPlane.continuous_coe.comp (point_slice 0)
  exact (c.pow 2).mul ((a.hol j).continuousOn.comp_continuous c fun s => (point s 0).im_pos)

theorem axis_integrable (j : Fin 6) : Integrable (fun s => a.axis s j) (arc L) :=
  (a.axis_continuous j).integrableOn_Icc

theorem axis_norm (s : ℝ) (x : SixVector) :
    ‖evaluate (a.axis s) x‖ = ‖evaluate (row (u.proj (point s 0))) x‖ := by
  have h := a.energy (point s 0) x
  have n : ‖(point s 0 : ℂ)‖ = (point s 0).im := by
    rw [point_flat,norm_mul,Complex.norm_I,one_mul,Complex.norm_exp]
    have k : (point s 0).im = Real.exp s := by rw [point_im]; simp
    rw [k]; simp
  have e : ‖evaluate (a.axis s) x‖^2 = ‖evaluate (row (u.proj (point s 0))) x‖^2 := by
    change ‖a.along s x‖^2 = _
    rw [a.along_form,norm_mul,norm_pow,n,←h]
    change ((point s 0).im^2*‖∑ j, a.ψ j (point s 0)*x j‖)^2 = _
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp e

/-- The periods of the six differentials, conjugated: the gradient of the length. -/
def gradient (j : Fin 6) : ℂ := conj (∫ s, a.axis s j ∂arc L)

/-- The first variation of the length in the direction x. -/
theorem variation (x : SixVector) :
    (∫ s, (a.along s x).re ∂arc L) = ∑ j, ((a.gradient j).re*(x j).re+(a.gradient j).im*(x j).im) := by
  have i (j : Fin 6) := (a.axis_integrable j).mul_const (x j)
  have e : (∫ s, (a.along s x).re ∂arc L) = (∫ s, a.along s x ∂arc L).re :=
    integral_re (𝕜 := ℂ) (f := fun s => a.along s x)
      (integrable_finset_sum (μ := arc L) univ (f := fun j s => a.axis s j*x j) fun j _ => i j)
  rw [e]
  change (∫ s, ∑ j, a.axis s j*x j ∂arc L).re = _
  rw [integral_finset_sum _ (fun j _ => i j),Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_mul_const,gradient,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring
end Frame

/-- A vector of the tangent space in the two real coordinates. -/
def realize (x : SixVector) : WolpertData.Space := Fin.append (fun j => (x j).re) (fun j => (x j).im)

theorem left_realize (x : SixVector) : WolpertData.left (realize x) = fun j => (x j).re := by
  funext j; exact Fin.append_left (m := 6) (n := 6) (fun j => (x j).re) (fun j => (x j).im) j
theorem right_realize (x : SixVector) : WolpertData.right (realize x) = fun j => (x j).im := by
  funext j; exact Fin.append_right (m := 6) (n := 6) (fun j => (x j).re) (fun j => (x j).im) j

theorem realize_dot (x y : SixVector) :
    dot (realize x) (realize y) = ∑ j, ((x j).re*(y j).re+(x j).im*(y j).im) := by
  rw [WolpertData.blocks,left_realize,right_realize,left_realize,right_realize,sum_add_distrib]; rfl

theorem realize_norm (x : SixVector) : dot (realize x) (realize x) = sqSize x := by
  rw [realize_dot]
  exact sum_congr rfl fun j _ => by rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]

/-- The quarter turn is multiplication by i. -/
theorem realize_turn (x y : SixVector) :
    dot (realize x) (WolpertData.turn (realize y)) = (∑ j, x j*conj (y j)).im := by
  have l : WolpertData.left (WolpertData.turn (realize y)) = fun j => -(y j).im := by
    funext j; simp [WolpertData.left,WolpertData.turn,right_realize]
  have r : WolpertData.right (WolpertData.turn (realize y)) = fun j => (y j).re := by
    funext j; exact (Fin.append_right _ _ j).trans (congrFun (left_realize y) j)
  rw [WolpertData.blocks,left_realize,right_realize,l,r,Complex.im_sum,dot,dot,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Complex.mul_im,Complex.conj_re,Complex.conj_im]

/-- The action of a symmetry on tangent vectors. Reflections act by the
opposite sign on the imaginary part, that is, conjugate linearly. -/
def pull (g : WolpertData.Group) (x : SixVector) : SixVector := fun j =>
  ⟨∑ i, (x i).re*(Fano.six true).R g i j,∑ i, (x i).im*(Fano.six false).R g i j⟩

structure FrameFields (t L : ℝ) where
  Ω : Type
  [top : TopologicalSpace Ω]
  [compact : CompactSpace Ω]
  [point₀ : Nonempty Ω]
  [meas : MeasurableSpace Ω]
  [borel : BorelSpace Ω]
  μ : Measure Ω
  [finite : IsFiniteMeasure μ]
  [full : μ.IsOpenPosMeasure]
  lifts : ℕ → Lift L μ
  covering : ∀ i ∈ range 21, Continuous (lifts i).proj
  ht : 0 ≤ t
  hu : t ≤ 0.14
  origin : Box.Point
  reference : Box.Reference L origin
  /-- The harmonic frame. The Beltrami coefficient is its value on the zeroth column. -/
  seed : SixVector
  seed_norm : sqSize seed = t^2
  row : Ω → SixVector
  localChart : ∀ p x, Stability.Centered (evaluate (row p) x) (√(sqSize x))
  measurable_row : ∀ j, AEStronglyMeasurable (fun p => row p j) μ
  /-- The frame is orthonormal for the Petersson product. -/
  unitary : ∀ x, (∫ p, ‖evaluate (row p) x‖^2 ∂μ) = sqSize x
  /-- It comes from six holomorphic quadratic differentials. -/
  frames : ∀ i ∈ range 21, Frame (lifts i) row
  v : Ω → ℝ
  dv : Ω → ℂ
  Z : Ω → ℝ
  dZ : Ω → ℂ
  continuous : Continuous v ∧ Continuous Z ∧ Continuous (fun p => ‖evaluate (row p) ((turns seed seed_norm).col 0)‖^2)
  measurable_dv : AEStronglyMeasurable dv μ
  bounded : ∃ C, ∀ p, ‖dv p‖ ≤ C ∧ ‖dZ p‖ ≤ C
  Test : (Ω → ℝ) → (Ω → ℂ) → Prop
  test_one : Test (fun _ => 1) (fun _ => 0)
  test_v : Test v dv
  test_Z : Test Z dZ
  /-- Truncations of v are admissible, with the truncated gradient. -/
  test_below : ∀ c, Test (fun p => max (c-v p) 0) (fun p => if v p < c then -dv p else 0)
  test_above : ∀ c, Test (fun p => max (v p-c) 0) (fun p => if c < v p then dv p else 0)
  /-- The negative part of Z is admissible. -/
  test_neg : Test (fun p => max (-Z p) 0) (fun p => if Z p < 0 then -dZ p else 0)
  /-- The curvature equation for the conformal factor. -/
  curvature : ∀ f df, Test f df →
    (∫ p, pairing (evaluate (row p) ((turns seed seed_norm).col 0)) (dv p) (df p) ∂μ) +
      (∫ p, reaction (‖evaluate (row p) ((turns seed seed_norm).col 0)‖^2) (v p) * f p ∂μ) = 0
  /-- The potential of the 21 curves: (2-Δ)Z is their arclength measure. -/
  potential : ∀ f df, Test f df →
    (∑ i ∈ range 21, (∫ s, f ((lifts i).proj (point s 0)) ∂arc L)) =
      (∫ p, inner₀ (df p) (dZ p) ∂μ) + 2*(∫ p, f p * Z p ∂μ)
  measurable_dZ : Measurable dZ
  /-- One-sided derivatives of Z on the two sides of each curve. -/
  right : ∀ i ∈ range 21, Slope (lifts i) Z dZ 1
  left : ∀ i ∈ range 21, Slope (lifts i) Z dZ (-1)
  /-- The 336 symmetries of the Klein quartic, as maps of the surface. -/
  motion : WolpertData.Group → Ω → Ω
  motion_measure : ∀ g, MeasurePreserving (motion g) μ μ
  motion_frame : ∀ g p x, ‖evaluate (row (motion g p)) x‖ = ‖evaluate (row p) (pull g x)‖
  motion_Z : ∀ g p, Z (motion g p) = Z p
  motion_dZ : ∀ g, ∀ᵐ p ∂μ, ‖dZ (motion g p)‖ = ‖dZ p‖
  /-- They permute the 21 curves, by a shift or a reversal of the parameter. -/
  perm : WolpertData.Act
  side : WolpertData.Group → Fin 21 → ℝ
  side_unit : ∀ g i, side g i = 1 ∨ side g i = -1
  shift : WolpertData.Group → Fin 21 → ℝ
  motion_curve : ∀ g (i : Fin 21) s, motion g ((lifts i).proj (point s 0)) =
    (lifts (perm g i)).proj (point (side g i*s+shift g i) 0)
  /-- Pulling back a quadratic differential along a curve. -/
  motion_trace : ∀ g (i : Fin 21) s x,
    ((frames (perm g i) (mem_range.mpr (perm g i).isLt)).along (side g i*s+shift g i) x).re =
      ((frames i (mem_range.mpr i.isLt)).along s (pull g x)).re

attribute [instance] FrameFields.top FrameFields.compact FrameFields.point₀ FrameFields.meas
  FrameFields.borel FrameFields.finite FrameFields.full

namespace FrameFields
variable {t L : ℝ} (a : FrameFields t L)

theorem size (x : SixVector) (p : a.Ω) : ‖evaluate (a.row p) x‖ ≤ 0.51*√(sqSize x) :=
  (a.localChart p x).bound (sqrt_nonneg _)

theorem value_measurable (x : SixVector) : AEStronglyMeasurable (fun p => evaluate (a.row p) x) a.μ :=
  by
    have h := Finset.aestronglyMeasurable_sum (μ := a.μ) univ (f := fun j p => a.row p j*x j)
      fun j _ => (a.measurable_row j).mul_const _
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [Finset.sum_apply]; rfl

theorem value_integrable (x : SixVector) : Integrable (fun p => ‖evaluate (a.row p) x‖^2) a.μ := by
  refine (integrable_const ((0.51*√(sqSize x))^2)).mono' ((a.value_measurable x).norm.pow 2)
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (a.size x p) 2

def start : SixVector := (turns a.seed a.seed_norm).col 0

/-- On rotations the action is complex linear and gives the translates of the seed. -/
theorem pull_even (g : Fin 168) : pull (Rotation.number g).val a.start = (turns a.seed a.seed_norm).col g := by
  have z : a.start = a.seed := by
    funext j
    change (∑ i, a.seed i*((Fano.six true).R (Rotation.number 0).val i j:ℂ)) = _
    have o (i : Fin 6) : (Fano.six true).R (Rotation.number 0).val i j = if i = j then 1 else 0 := by
      rw [Rotation.number_zero]; exact Rotation.model_zero i j
    simp only [o]
    rw [sum_eq_single j (fun i _ n => by simp [n]) (by simp)]
    simp
  rw [z]
  funext j
  change _ = ∑ i, a.seed i*((Fano.six true).R (Rotation.number g).val i j:ℂ)
  apply Complex.ext
  · simp [pull,Complex.re_sum]
  · simp [pull,Complex.im_sum,Rotation.model_even]

def toWeak : WeakFields t L where
  Ω := a.Ω
  μ := a.μ
  lifts := a.lifts
  covering := a.covering
  ht := a.ht
  hu := a.hu
  origin := a.origin
  reference := a.reference
  seed := a.seed
  seed_norm := a.seed_norm
  row := a.row
  localChart := a.localChart
  mass := (a.unitary _).trans ((turns a.seed a.seed_norm).unitary 0)
  form i hi := (a.frames i hi).form _
  v := a.v
  dv := a.dv
  Z := a.Z
  dZ := a.dZ
  continuous := a.continuous
  measurable := ⟨a.value_measurable _,a.measurable_dv⟩
  bounded := a.bounded
  Test := a.Test
  test_one := a.test_one
  test_v := a.test_v
  test_Z := a.test_Z
  test_below := a.test_below
  test_above := a.test_above
  test_neg := a.test_neg
  curvature := a.curvature
  potential := a.potential
  measurable_dZ := a.measurable_dZ
  right := a.right
  left := a.left
  motion g := a.motion (Rotation.number g).val
  motion_measure g := a.motion_measure _
  motion_frame g p := by
    rw [←a.pull_even g]
    exact a.motion_frame _ _ _
  motion_Z g := a.motion_Z _
  motion_dZ g := a.motion_dZ _
  perm g := a.perm (Rotation.number g).val
  side g := a.side (Rotation.number g).val
  side_unit g := a.side_unit _
  shift g := a.shift (Rotation.number g).val
  motion_curve g := a.motion_curve _

/-- The gradient of the i-th length. -/
def gradient (i : ℕ) : SixVector := if h : i ∈ range 21 then (a.frames i h).gradient else 0

theorem gradient_eq {i : ℕ} (h : i ∈ range 21) : a.gradient i = (a.frames i h).gradient := dif_pos h

theorem trace_eq {i : ℕ} (h : i ∈ range 21) (s : ℝ) :
    a.toWeak.toHarmonic.X i s = ((a.frames i h).along s a.start).re := by
  rw [HarmonicFields.X,dif_pos h,Frame.along_form]
  change (conj ((Complex.I*Complex.exp (conj ((s:ℂ)+Strip.Holomorphic.height 0*Complex.I)))^2*
    ((a.frames i h).form a.start).φ (Complex.I*Complex.exp (conj ((s:ℂ)+Strip.Holomorphic.height 0*Complex.I))))).re = _
  rw [Complex.conj_re,←point_flat]

/-- Naturality of the periods: the gradients are permuted by the symmetries. -/
theorem equivariant (g : WolpertData.Group) (i : Fin 21) (x : SixVector) :
    dot (realize (a.gradient (a.perm g i))) (realize x) = dot (realize (a.gradient i)) (realize (pull g x)) := by
  have hi : i.val ∈ range 21 := mem_range.mpr i.isLt
  have hj : (a.perm g i).val ∈ range 21 := mem_range.mpr (a.perm g i).isLt
  rw [a.gradient_eq hi,a.gradient_eq hj,realize_dot,realize_dot,←Frame.variation,←Frame.variation]
  have hL := reference_pos a.reference
  let τ := Turn.turn hL (a.side g i) (a.shift g i) (a.side_unit g i)
  have m : MeasurePreserving τ (arc L) (arc L) := Turn.turn_preserving hL _ _ _
  rw [←m.integral_comp τ.measurableEmbedding]
  apply integral_congr_ae
  unfold arc
  rw [←restrict_Ioc_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [←a.motion_trace g i s x]
  obtain ⟨n,hn⟩ := Turn.raw_spec hL (a.side g i) (a.shift g i) s
  have p : Function.Periodic (fun s => ((a.frames _ hj).along s x).re) L := by
    intro s
    have k := (((a.frames _ hj).form x).periodic hL).period _
      (Strip.Holomorphic.line_mem (Strip.Holomorphic.height_lt 0) s)
    have f (s : ℝ) : ((a.frames _ hj).along s x).re =
        (((a.frames _ hj).form x).flatten (s+Strip.Holomorphic.height 0*Complex.I)).re := by
      rw [Frame.along_form,Quadratic.flatten,←point_flat,Complex.conj_re]
    change ((a.frames _ hj).along (s+L) x).re = ((a.frames _ hj).along s x).re
    rw [f,f,←k]
    congr 2; push_cast; ring
  have q := p.int_mul n (a.side g i*s+a.shift g i)
  change ((a.frames _ hj).along (Turn.turn hL _ _ _ s) x).re = _
  rw [Turn.turn_apply _ _ _ _ hs,hn]
  exact q
end FrameFields

/-- A deformation described by its fields, Wolpert's formula and the periods. -/
structure FrameDeformation (t L : ℝ) (x : Box.Point) where
  fields : FrameFields t L
  sign : ℝ
  orientation : sign = 1 ∨ sign = -1
  /-- Wolpert's formula: the symplectic product of two length gradients is the
  sum of the cosines of the crossing angles. All angles here are equal. -/
  wolpert : ∀ i ∈ range 21, ∀ j ∈ range 21,
    (∑ k, fields.gradient i k*conj (fields.gradient j k)).im =
      (sign*2*triangleAngle L)*(Darts.cosineEntry i j:ℝ)
  period : ∀ i ∈ range 21, Period L (fields.toWeak.toHarmonic.X i) (fields.toWeak.toHarmonic.Y i)
    (fields.toWeak.toHarmonic.toFields.surface.u i) x

namespace FrameDeformation
variable {t L : ℝ} {x : Box.Point} (d : FrameDeformation t L x)

theorem equivariant_left (g : WolpertData.Group) (i : Fin 6) (j : Fin 21) :
    ∑ k, (Fano.six true).R g i k*(d.fields.gradient j k).re = (d.fields.gradient (d.fields.perm g j) i).re := by
  have h := d.fields.equivariant g j (Pi.single i 1)
  rw [realize_dot,realize_dot] at h
  simp only [pull] at h
  have p (k : Fin 6) : ((Pi.single i 1 : SixVector) k).re = if k = i then 1 else 0 := by
    by_cases e : k = i
    · subst e; simp
    · simp [e]
  have q (k : Fin 6) : ((Pi.single i 1 : SixVector) k).im = 0 := by
    by_cases e : k = i
    · subst e; simp
    · simp [e]
  simp only [p,q] at h
  simp only [ite_mul,one_mul,zero_mul,mul_ite,mul_one,mul_zero,add_zero,sum_const_zero,sum_ite_eq,sum_ite_eq',Finset.mem_univ,if_true] at h
  rw [h]
  exact sum_congr rfl fun k _ => mul_comm _ _

theorem equivariant_right (g : WolpertData.Group) (i : Fin 6) (j : Fin 21) :
    ∑ k, (Fano.six false).R g i k*(d.fields.gradient j k).im = (d.fields.gradient (d.fields.perm g j) i).im := by
  have h := d.fields.equivariant g j (Pi.single i Complex.I)
  rw [realize_dot,realize_dot] at h
  simp only [pull] at h
  have p (k : Fin 6) : ((Pi.single i Complex.I : SixVector) k).im = if k = i then 1 else 0 := by
    by_cases e : k = i
    · subst e; simp
    · simp [e]
  have q (k : Fin 6) : ((Pi.single i Complex.I : SixVector) k).re = 0 := by
    by_cases e : k = i
    · subst e; simp
    · simp [e]
  simp only [p,q] at h
  simp only [ite_mul,one_mul,zero_mul,mul_ite,mul_one,mul_zero,zero_add,sum_const_zero,sum_ite_eq,sum_ite_eq',Finset.mem_univ,if_true] at h
  rw [h]
  exact sum_congr rfl fun k _ => mul_comm _ _

def variations : WeakVariations d.fields.toWeak.toHarmonic.toFields
    (fun i => ∫ s, d.fields.toWeak.toHarmonic.X i s ∂arc L) where
  v := realize d.fields.start
  norm := (realize_norm _).trans ((turns d.fields.seed d.fields.seed_norm).unitary 0)
  grad i := realize (d.fields.gradient i)
  variation i hi := by
    simp only [d.fields.trace_eq hi]
    rw [Frame.variation,realize_dot,d.fields.gradient_eq hi]
  f i p := ‖evaluate (d.fields.row p) (d.fields.gradient i)‖^2
  integrable i _ := d.fields.value_integrable _
  nonneg i _ p := sq_nonneg _
  mass i _ := (d.fields.unitary _).trans (realize_norm _).symm
  form i hi := (d.fields.frames i hi).form _
  self i hi := by
    have h := (d.fields.frames i hi).variation (d.fields.gradient i)
    simp only [Frame.along_form] at h
    refine Eq.trans ?_ h.symm
    rw [realize_dot,d.fields.gradient_eq hi]
  sign := d.sign
  orientation := d.orientation
  crossings i hi j hj := (realize_turn _ _).trans (d.wolpert i hi j hj)
  act := d.fields.perm
  equivP g i j := by
    change ∑ k, (Fano.six true).R g i k*WolpertData.left (realize (d.fields.gradient j)) k =
      WolpertData.left (realize (d.fields.gradient (d.fields.perm g j))) i
    rw [left_realize,left_realize]; exact d.equivariant_left g i j
  equivQ g i j := by
    change ∑ k, (Fano.six false).R g i k*WolpertData.right (realize (d.fields.gradient j)) k =
      WolpertData.right (realize (d.fields.gradient (d.fields.perm g j))) i
    rw [right_realize,right_realize]; exact d.equivariant_right g i j

def toDeformation : Deformation t L x :=
  WeakDeformation.toDeformation {
    fields := d.fields.toWeak
    variations := d.variations
    period := d.period
    basis := fun i => (d.fields.frames i (mem_range.mpr i.isLt)).axis
    regular := fun i j => ((d.fields.frames i (mem_range.mpr i.isLt)).axis_continuous j).continuousOn
    phase := fun i s y => (d.fields.frames i (mem_range.mpr i.isLt)).axis_norm s y }
end FrameDeformation

#print axioms FrameDeformation.toDeformation
end
end Klein.Core.Cylinder
