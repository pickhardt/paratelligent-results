import NRFano
import QGMove
import HFCharacter

/-! # The rotations of the Klein quartic on the tangent space
The 168 orientation-preserving elements among the 336 symmetries act on the
six-dimensional tangent model by explicit orthogonal matrices. The character
counts needed for Schur orthogonality are proved from the group table, so a
rotation action is determined by one vector, the harmonic parameter. -/
namespace Klein.Core.Rotation
open Finset Klein.Stability.Symmetry Klein.Stability.ComplexColumn
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 35000

/-- An orientation-preserving symmetry. -/
abbrev Even := {g : Stability.Symmetry.G // (item g).sign = true}

theorem even_card : Fintype.card Even = 168 := by decide +kernel

theorem even_classes : ∀ i : Fin 9,
    (univ.filter fun h : Even => Projective.cls h.val = i).card =
      ([1,21,0,56,42,0,48,0,0] : List ℕ)[i.val]'(by simp) := by decide +kernel

def neutral : Even := ⟨0,by decide +kernel⟩

/-- A numbering of the rotations that starts with the identity. -/
def number : Fin 168 ≃ Even :=
  (Equiv.swap 0 (Fintype.equivFinOfCardEq even_card neutral)).trans (Fintype.equivFinOfCardEq even_card).symm

theorem number_zero : number 0 = neutral := by simp [number]

theorem relative_even (g h : Stability.Symmetry.G) (hg : (item g).sign = true) :
    (item (Projective.relative g h)).sign = (item h).sign := by
  have k := Klein.Stability.Tiles.Triangulation.times_sign g (Projective.relative g h)
  rw [Projective.times_relative,if_pos hg] at k
  exact k.symm

def within (g : Even) : Equiv.Perm Even :=
  (Projective.relative g.val).subtypeEquiv fun h => by rw [relative_even g.val h g.property]

theorem even_sum (f : ℝ → ℝ) : (∑ h : Even, f (weight true (Projective.cls h.val))) =
    f 6 + 21*f 2 + 98*f 0 + 48*f (-1) := by
  rw [←sum_fiberwise_of_maps_to (t := (univ : Finset (Fin 9))) (g := fun h : Even => Projective.cls h.val)
    (fun _ _ => mem_univ _)]
  have k (i : Fin 9) : (∑ h ∈ univ.filter (fun h : Even => Projective.cls h.val = i),
      f (weight true (Projective.cls h.val))) =
      (univ.filter fun h : Even => Projective.cls h.val = i).card * f (weight true i) := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_congr rfl fun h hh => by rw [(mem_filter.mp hh).2]
  simp only [k,even_classes]
  simp +decide [Fin.sum_univ_succ,weight]
  ring

abbrev model := Fano.six true

theorem model_dot (g h : Stability.Symmetry.G) :
    dot (fun ij : V × V => model.R g ij.1 ij.2) (fun ij => model.R h ij.1 ij.2) =
      weight true (Projective.cls (Projective.relative g h)) := by
  have e : dot (fun ij : V × V => model.R g ij.1 ij.2) (fun ij => model.R h ij.1 ij.2) =
      ∑ i, dot (model.R g i) (model.R h i) := by
    unfold dot; rw [Fintype.sum_prod_type]
  rw [e]
  simp only [model.orthogonal]
  exact model.character _

/-- The rows of each matrix are orthonormal. -/
theorem model_rows (g : Stability.Symmetry.G) (i j : V) :
    dot (model.R g i) (model.R g j) = if i = j then 1 else 0 := by
  have o (a b : V) : dot (model.R g a) (model.R g b) = model.R 0 b a := by
    rw [model.orthogonal]
    change model.R (Projective.relative g g) b a = _
    rw [Projective.unit]
  -- the Gram matrix is an idempotent of trace six
  have z (a b : V) : dot (model.R 0 a) (model.R 0 b) = model.R 0 b a := by
    rw [model.orthogonal]
    change model.R (Projective.relative 0 0) b a = _
    rw [Projective.unit]
  have tr : ∑ a, model.R 0 a a = 6 := by
    rw [model.character]; change weight true (Projective.cls (Projective.relative 0 0)) = 6
    rw [Projective.unit,show Projective.cls 0 = 0 by decide +kernel]
    simp [weight]
  have sq : (∑ a, ∑ b, (model.R 0 a b - if a = b then 1 else 0)^2) = 0 := by
    have r (a : V) : (∑ b, (model.R 0 a b - if a = b then 1 else 0)^2) =
        dot (model.R 0 a) (model.R 0 a) - 2*model.R 0 a a + 1 := by
      simp only [sub_sq,sum_add_distrib,sum_sub_distrib,dot]
      simp [sq,mul_assoc]
    simp only [r,z,sum_add_distrib,sum_sub_distrib,←mul_sum,tr]
    norm_num
  have p := (sum_eq_zero_iff_of_nonneg (fun a _ => sum_nonneg fun b _ => sq_nonneg _)).mp sq j (mem_univ _)
  have q := (sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg _)).mp p i (mem_univ _)
  rw [o,sub_eq_zero.mp (pow_eq_zero_iff (by norm_num) |>.mp q)]
  simp only [eq_comm]

theorem model_zero (i j : V) : model.R 0 i j = if i = j then 1 else 0 := by
  have e := model_rows 0 j i
  rw [model.orthogonal] at e
  change model.R (Projective.relative 0 0) i j = _ at e
  rw [Projective.unit] at e
  rw [e]; simp only [eq_comm]

/-- Rotations keep the colour of points and lines in the Fano plane. -/
theorem even_color (g : Even) (x : Fano.P) : (Fano.act (item g.val) (Fano.point x)).1 = false := by
  revert g x; decide +kernel

/-- The two tangent representations agree on the rotations. -/
theorem model_even (g : Even) (i j : V) : (Fano.six false).R g.val i j = (Fano.six true).R g.val i j := by
  change Fano.image false (Fano.act (item g.val)) i j = Fano.image true (Fano.act (item g.val)) i j
  simp only [Fano.image,combo,Fano.W,even_color,Bool.false_eq_true,if_false]

/-- The rotation action attached to a tangent vector. -/
def action {t : ℝ} (seed : SixVector) (h : sqSize seed = t^2) : Action t where
  R g ij := model.R (number g).val ij.1 ij.2
  counts g f := by
    simp only [model_dot]
    rw [Equiv.sum_comp number (fun h : Even => f (weight true (Projective.cls
      (Projective.relative (number g).val h.val))))]
    exact (Equiv.sum_comp (within (number g)) (fun h : Even => f (weight true (Projective.cls h.val)))).trans
      (even_sum f)
  norm g := by
    rw [model_dot]
    rw [Projective.unit]
    have c : Projective.cls 0 = 0 := by decide +kernel
    rw [c]; simp [weight]
  seed := seed
  unitary g := by
    have tr (j k : V) : (∑ i, model.R (number g).val i j * model.R (number g).val i k) =
        if j = k then 1 else 0 := by
      let A : Matrix V V ℝ := fun i j => model.R (number g).val i j
      have a : A * A.transpose = 1 := by
        ext i j
        simpa [Matrix.mul_apply,Matrix.one_apply,dot] using model_rows (number g).val i j
      have b := congrFun (congrFun (Matrix.mul_eq_one_comm.mp a) j) k
      simpa [Matrix.mul_apply,Matrix.one_apply] using b
    rw [←h]
    apply Complex.ofReal_injective
    simp only [sqSize,Complex.ofReal_sum]
    simp only [←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
    simp only [map_sum,map_mul,Complex.conj_ofReal,sum_mul_sum]
    rw [sum_comm]
    have s (i : V) : (∑ j, ∑ k, seed i * (model.R (number g).val i j:ℂ) *
        ((starRingEnd ℂ) (seed k) * (model.R (number g).val k j:ℂ))) = seed i * (starRingEnd ℂ) (seed i) := by
      rw [sum_comm]
      have t (k : V) : (∑ j, seed i * (model.R (number g).val i j:ℂ) *
          ((starRingEnd ℂ) (seed k) * (model.R (number g).val k j:ℂ))) =
          seed i * (starRingEnd ℂ) (seed k) * ((if i = k then 1 else 0 : ℝ):ℂ) := by
        rw [←model_rows (number g).val i k,dot,Complex.ofReal_sum,mul_sum]
        exact sum_congr rfl fun j _ => by push_cast; ring
      simp only [t]
      rw [sum_eq_single i (fun k _ n => by simp [Ne.symm n]) (by simp)]
      simp
    exact sum_congr rfl fun i _ => s i

#print axioms action
end
end Klein.Core.Rotation
