import QVDimension

/-! Quadratic interpolation on the punctured cone. Six Fourier moments determine
a section of weight two. On the six-dimensional space of conics the moment
map has trivial kernel, so it interpolates every such section. -/
namespace Klein.Stability.Tiles.Triangulation
open Symmetry.Canonical Filter Topology Jets CyclicCover Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option maxRecDepth 29000

namespace Conics

def poly : (Fin 6 → ℂ) →ₗ[ℂ] (Triple → ℂ) where
  toFun c p := ∑ i, c i * productAt p i
  map_add' c d := by
    funext p
    simp only [Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' k c := by
    funext p
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum,mul_assoc]

def extract (w : ℂ) : (Triple → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) where
  toFun H j := CyclicCover.coefficient H w j.castSucc 1
  map_add' p q := by
    funext j
    simp only [CyclicCover.coefficient,moment,Pi.add_apply,add_div,sum_add_distrib]
  map_smul' k p := by
    funext j
    simp only [CyclicCover.coefficient,moment,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum,mul_div_assoc]

theorem section_poly (c : Fin 6 → ℂ) : ConeSection Cone 2 (poly c) where
  scale p _ k _ := by
    change ∑ i, c i * productAt (k • p) i = k^2 * ∑ i, c i * productAt p i
    simp only [product_smul,mul_sum,mul_left_comm (k^2)]
  hol f hf _ := by
    exact Finset.analyticAt_sum univ fun i _ =>
      analyticAt_const.fun_mul ((hf (mono i).1).fun_mul (hf (mono i).2))

theorem size_mono (p : Triple) (i : Fin 3) : ‖p i‖ ≤ size p := by
  fin_cases i
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

theorem bound_poly (c : Fin 6 → ℂ) : Bounded (poly c) (∑ i, ‖c i‖) := by
  refine ⟨sum_nonneg fun i _ => norm_nonneg _,?_⟩
  intro p _
  change ‖∑ i, c i * productAt p i‖ ≤ _
  rw [sum_mul]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul,productAt,norm_mul,sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (size_mono p _) (size_mono p _)
    (norm_nonneg _) ((norm_nonneg _).trans (size_mono p 0))) (norm_nonneg _)

theorem onto (w : ℂ) (hw : w^7=1) (ne : w ≠ 1) :
    Function.Surjective ((extract w).comp poly) := by
  apply LinearMap.injective_iff_surjective.mp
  intro c d h
  have g : extract w (poly (c-d)) = 0 := by
    rw [← LinearMap.comp_apply,map_sub,h,sub_self]
  apply sub_eq_zero.mp
  funext i
  apply no_conic
  intro p hp ep
  exact determine _ (section_poly (c-d)) _ (bound_poly (c-d)) w hw ne (fun j => congrFun g j)
    p ⟨hp,ep⟩

end Conics

theorem quadratic_on_cone (H : Triple → ℂ) (s : ConeSection Cone 2 H)
    (b : ∃ C, Bounded H C) :
    ∃ c : Fin 6 → ℂ, ∀ p, Cone p → H p = ∑ i, c i * productAt p i := by
  obtain ⟨w,hw,ne⟩ := seventh_exists
  obtain ⟨c,hc⟩ := Conics.onto w hw ne (Conics.extract w H)
  have se := Conics.section_poly c
  have sd : ConeSection Cone 2 (H - Conics.poly c) := by
    refine ⟨?_,?_⟩
    · intro p hp k hk
      simp only [Pi.sub_apply,s.scale _ hp _ hk,se.scale _ hp _ hk,mul_sub]
    · exact fun f hf h => (s.hol f hf h).fun_sub (se.hol f hf h)
  obtain ⟨C,a,e⟩ := b
  obtain ⟨a',e'⟩ := Conics.bound_poly c
  have bd : Bounded (H - Conics.poly c) (C + ∑ i, ‖c i‖) := by
    refine ⟨add_nonneg a a',?_⟩
    intro p hp
    rw [add_mul]
    exact le_trans (norm_sub_le _ _) (add_le_add (e p hp) (e' p hp))
  have vanished : Conics.extract w (H - Conics.poly c) = 0 := by
    rw [map_sub,←LinearMap.comp_apply,hc,sub_self]
  refine ⟨c,fun p hp => sub_eq_zero.mp ?_⟩
  exact determine _ sd _ bd w hw ne (fun j => congrFun vanished j) p hp

#print axioms quadratic_on_cone
end
end Klein.Stability.Tiles.Triangulation
