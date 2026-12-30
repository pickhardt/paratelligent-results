import IJetIntegral
import ILadderJet
import IJetDiff

/-! # Adjoint relations for the ordinary jet moments

The product of two jets of orders i and j has weight i+j+2.
Moving a single raising operator across the Hermitian integral
therefore gives the first moment relation at i+j+1 = k+l. The
second relation follows by exchanging the two products and using
the vanishing lowering coefficient at order zero. -/
namespace Bolza.Crossing.Moment
open MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 17000

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

private theorem int_prod {f g : X → ℂ} (hf : MemLp f ⊤ μ) (hg : MemLp g ⊤ μ) :
    Integrable (fun x => f x * star (g x)) μ := by
  have u : MemLp (fun x => star (g x)) ⊤ μ := by
    refine hg.norm.mono' (continuous_star.comp_aestronglyMeasurable hg.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_star]
  exact (show MemLp (fun x => f x * star (g x)) ⊤ μ from u.mul' hf).integrable le_top

private theorem dot_terms {f g h : X → ℂ}
    (hf : MemLp f ⊤ μ) (hg : MemLp g ⊤ μ) (hh : MemLp h ⊤ μ) (s t : ℝ) :
    (dot μ (s • f + t • g) h).re =
      s * (dot μ f h).re + t * (dot μ g h).re := by
  simp only [dot,Pi.add_apply,Pi.smul_apply,Complex.real_smul,add_mul,mul_assoc]
  rw [integral_add ((int_prod hf hh).const_mul _) ((int_prod hg hh).const_mul _),
    integral_const_mul,integral_const_mul,Complex.add_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul]

namespace Ladder
variable (A : Ladder μ) (P : JetPair μ) (jet : ∀ a, A.Generated (V P a))

include jet

omit [IsFiniteMeasure μ] in
theorem jet_bounded : Bounded P := by
  intro a i
  have h := A.bounded _ _ ((jet a).smooth i)
  have e : P.u a i = fun x => ((2:ℂ)^i)⁻¹ * V P a i x := by
    funext x
    rw [V,inv_mul_cancel_left₀ (pow_ne_zero i two_ne_zero)]
  rw [e]
  exact h.const_mul _

omit [IsFiniteMeasure μ] in
private theorem pair_mem (a b : Fin 2) (i j : ℕ) :
    MemLp (V P a i * V P b j) ⊤ μ :=
  A.bounded _ _ (A.mul _ _ _ _ ((jet a).smooth i) ((jet b).smooth j))

theorem table_dot (a b c d : Fin 2) (i j k l : ℕ) :
    table P a b c d i j k l =
      (dot μ (V P a i * V P b j) (V P c k * V P d l)).re :=
  integral_re (int_prod (pair_mem A P jet a b i j) (pair_mem A P jet c d k l))

private theorem table_flip (a b c d : Fin 2) (i j k l : ℕ) :
    table P a b c d i j k l = table P c d a b k l i j := by
  rw [table_dot A P jet,table_dot A P jet,dot_flip,Complex.star_def,Complex.conj_re]

private theorem left_table (a b c d : Fin 2) (i j k l : ℕ) (eq : i+j+1 = k+l) :
    table P a b c d (i+1) j k l + table P a b c d i (j+1) k l =
      down k * table P a b c d i j (k-1) l + down l * table P a b c d i j k (l-1) := by
  have e : i+1+(j+1)+1 = k+1+(l+1) := by omega
  have f := A.mul _ _ _ _ ((jet a).smooth i) ((jet b).smooth j)
  have g := A.mul _ _ _ _ ((jet c).smooth k) ((jet d).smooth l)
  have z := A.adj _ _ (V P c k * V P d l) f (e.symm ▸ g)
  rw [e,A.raise_mul _ _ _ _ ((jet a).smooth i) ((jet b).smooth j),
    (jet a).next,(jet b).next,A.lower_mul k l _ _ ((jet c).smooth k) ((jet d).smooth l),
    (jet c).lower,(jet d).lower,smul_mul_assoc,mul_smul_comm] at z
  have h := congrArg Complex.re z
  have y := dot_terms (pair_mem A P jet a b (i+1) j) (pair_mem A P jet a b i (j+1))
    (pair_mem A P jet c d k l) 1 1
  simp only [one_smul,one_mul] at y
  rw [y,dot_flip μ (V P a i * V P b j),Complex.star_def,Complex.conj_re,
    dot_terms (pair_mem A P jet c d (k-1) l) (pair_mem A P jet c d k (l-1))
      (pair_mem A P jet a b i j)] at h
  rw [table_flip A P jet a b c d i j (k-1) l,table_flip A P jet a b c d i j k (l-1)]
  simp only [table_dot A P jet]
  exact h

theorem adjoint_table (a b c d : Fin 2) : Adjoint (table P a b c d) where
  left := left_table A P jet a b c d
  right i k l eq := by
    have h := left_table A P jet c d a b k l (i+1) 0 (by omega)
    have zero : down 0 = 0 := by simp [down]
    simpa only [table_flip A P jet c d a b,zero,zero_mul,add_zero,Nat.add_sub_cancel] using h

omit [IsFiniteMeasure μ] in
theorem smooth_product (a c : Fin 2) : A.S 0 (P.u a 0 * star (P.u c 0)) := by
  have eq (b : Fin 2) : V P b 0 = P.u b 0 := by funext x; simp [V]
  simpa only [eq] using A.mixed 0 _ _ (jet a).base (jet c).base

omit [IsFiniteMeasure μ] in
theorem tower_raised (a c : Fin 2) (i : ℕ) :
    A.tower (P.u a 0 * star (P.u c 0)) i = raised P a c i := by
  have eq (b : Fin 2) : V P b 0 = P.u b 0 := by funext x; simp [V]
  have e := (jet a).tower_mul (jet c) i
  rw [eq,eq] at e
  exact e

theorem diag_tower (a b c d : Fin 2) (i : ℕ) :
    diag (table P a b c d) i =
      (dot μ (A.tower (P.u a 0 * star (P.u c 0)) i)
        (A.tower (P.u d 0 * star (P.u b 0)) i)).re := by
  have h (u v : Fin 2) : MemLp (raised P u v i) ⊤ μ := by
    have t := A.bounded _ _ (A.mixed i _ _ ((jet u).smooth i) (jet v).base)
    have e : V P v 0 = P.u v 0 := by funext x; simp [V]
    rw [e] at t
    exact t
  rw [diag,table_raised,tower_raised A P jet,tower_raised A P jet]
  exact integral_re (int_prod (h a c) (h d b))

#print axioms diag_tower
#print axioms table_dot
#print axioms adjoint_table
end Ladder
end
end Bolza.Crossing.Moment
