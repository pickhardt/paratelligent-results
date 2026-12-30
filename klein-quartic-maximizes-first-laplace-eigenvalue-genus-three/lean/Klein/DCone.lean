import DOpen
import DClear
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # A cone cut out by six linear inequalities

The two inequalities adjacent to a face give linear coordinates on it.
Subtract a multiple of the sum of the vertices until one of the defining
forms vanishes. The residue lies on that face and has two nonnegative
coordinates. If all inequalities were strict the subtracted multiple
contributes a positive weight at every vertex.
-/
namespace Klein.Hexagonal
open Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2600000

abbrev Ambient := Fin 3 → ℝ
abbrev Form := Ambient →ₗ[ℝ] ℝ

/-- A support and its two neighbors distinguish points. Their values
on a nearby triple of vertices form a triangular matrix. -/
theorem triple_injective (f g h : Form) (u v w : Ambient)
    (fu : f u = 0) (fv : f v = 0) (fw : 0 < f w)
    (gu : 0 < g u) (gv : g v = 0) (hu : h u = 0) (hv : 0 < h v)
    {p q : Ambient} (hf : f p = f q) (hg : g p = g q) (hh : h p = h q) : p = q := by
  let A : Ambient →ₗ[ℝ] Ambient := LinearMap.pi ![f,g,h]
  have onto : Function.Surjective A := by
    intro y
    let t := y 0 / f w
    let a := (y 1 - t * g w) / g u
    let b := (y 2 - t * h w) / h v
    refine ⟨t • w + a • u + b • v, ?_⟩
    funext j
    fin_cases j
    · change f _ = y 0
      simp only [map_add,map_smul,smul_eq_mul,fu,fv,mul_zero,add_zero]
      exact div_mul_cancel₀ _ fw.ne'
    · change g _ = y 1
      simp only [map_add,map_smul,smul_eq_mul,gv,mul_zero,add_zero,a]
      rw [div_mul_cancel₀ _ gu.ne']
      ring
    · change h _ = y 2
      simp only [map_add,map_smul,smul_eq_mul,hu,mul_zero,add_zero,b]
      rw [div_mul_cancel₀ _ hv.ne']
      ring
  apply LinearMap.injective_iff_surjective.mpr onto
  funext j
  fin_cases j
  · exact hf
  · exact hg
  · exact hh

/-- Incidence for a labeled hexagonal cone in three-space. -/
def CutsCone (F : Fin 6 → Form) (V : Fin 6 → Ambient) : Prop :=
  ∀ i j, if j = i ∨ j = i+1 then F i (V j) = 0 else 0 < F i (V j)

theorem cone_face {F : Fin 6 → Form} {V : Fin 6 → Ambient} (H : CutsCone F V)
    (i : Fin 6) (p : Ambient) (hp : F i p = 0)
    (hr : 0 ≤ F (i+1) p) (hl : 0 ≤ F (i-1) p) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ p = a • V i + b • V (i+1) := by
  have h₁ : ∀ j : Fin 6, ¬ (j+2 = j ∨ j+2 = j+1) := by decide
  have h₂ : ∀ j : Fin 6, ¬ (j = j+1 ∨ j = j+1+1) := by decide
  have h₃ : ∀ j : Fin 6, ¬ (j+1 = j-1 ∨ j+1 = j-1+1) := by decide
  have fu := H i i
  have fv := H i (i+1)
  have fw := H i (i+2)
  have gu := H (i+1) i
  have gv := H (i+1) (i+1)
  have hu := H (i-1) i
  have hv := H (i-1) (i+1)
  rw [if_pos (Or.inl rfl)] at fu gv
  rw [if_pos (Or.inr rfl)] at fv
  rw [if_pos (Or.inr (sub_add_cancel i 1).symm)] at hu
  rw [if_neg (h₁ i)] at fw
  rw [if_neg (h₂ i)] at gu
  rw [if_neg (h₃ i)] at hv
  refine ⟨F (i+1) p / F (i+1) (V i), F (i-1) p / F (i-1) (V (i+1)),
    div_nonneg hr gu.le, div_nonneg hl hv.le, ?_⟩
  apply triple_injective (F i) (F (i+1)) (F (i-1)) _ _ _ fu fv fw gu gv hu hv
  · simp [map_add,map_smul,fu,fv,hp]
  · simp [map_add,map_smul,gv,div_mul_cancel₀ _ gu.ne']
  · simp [map_add,map_smul,hu,div_mul_cancel₀ _ hv.ne']

theorem cone_weights {F : Fin 6 → Form} {V : Fin 6 → Ambient} (H : CutsCone F V)
    (p : Ambient) (hp : ∀ i, 0 ≤ F i p) :
    ∃ w : Fin 6 → ℝ, (∀ i, 0 ≤ w i) ∧
      ((∀ i, 0 < F i p) → ∀ i, 0 < w i) ∧ ∑ i, w i • V i = p := by
  let o := ∑ i, V i
  have ho (i : Fin 6) : 0 < F i o := by
    unfold o
    rw [map_sum]
    apply sum_pos'
    · intro j _
      have z := H i j
      split at z
      · exact z.ge
      · exact z.le
    · refine ⟨i+2,mem_univ _,?_⟩
      have k : ∀ j : Fin 6, ¬ (j+2 = j ∨ j+2 = j+1) := by decide
      simpa only [if_neg (k i)] using H i (i+2)
  obtain ⟨i,_,hm⟩ := exists_min_image univ (fun i => F i p / F i o) univ_nonempty
  let t := F i p / F i o
  have ht := div_nonneg (hp i) (ho i).le
  have z : F i (p - t • o) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ (ho i).ne', sub_self]
  have hn (j : Fin 6) : 0 ≤ F j (p - t • o) := by
    rw [map_sub,map_smul,smul_eq_mul,sub_nonneg]
    exact (le_div_iff₀ (ho j)).mp (hm j (mem_univ _))
  obtain ⟨a,b,ha,hb,he⟩ := cone_face H i _ z (hn _) (hn _)
  let w := fun j : Fin 6 => t + (if j = i then a else 0) + (if j = i+1 then b else 0)
  have heq (j : Fin 6) : t ≤ w j := by
    unfold w
    split_ifs <;> linarith only [ha,hb]
  refine ⟨w, fun j => ht.trans (heq j),fun h j => lt_of_lt_of_le
    (div_pos (h i) (ho i)) (heq j), ?_⟩
  simp only [w,add_smul,ite_smul,zero_smul,sum_add_distrib,sum_ite_eq',mem_univ,if_true,← smul_sum]
  rw [add_assoc, ← he]
  exact add_sub_cancel _ _

#print axioms cone_weights
end
end Klein.Hexagonal
