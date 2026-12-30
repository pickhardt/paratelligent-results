import IMotionDisk
import GeoProper

/-! # Compact projection for the regular wide family

Apply the compact-piece argument to the wider polynomial. Only
the affine and reciprocal equations enter the proof of properness. -/
namespace Bolza.PC.Wide.Parameters
open Bolza.PC.Parameters (locus piece compact_piece)
noncomputable section
open Set Filter Topology
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option Elab.async false
variable (a : Parameters) {B : Type} [TopologicalSpace B]

structure Cover (param : B → ℂ) (T : Type) [TopologicalSpace T] where
  π : T → B
  cont : Continuous π
  affine : B × ℂ × ℂ → T
  infinity : B × ℂ × ℂ → T
  affine_cont : ContinuousOn affine (locus a.poly param)
  infinity_cont : ContinuousOn infinity (locus a.reciprocalFamily param)
  affine_proj : ∀ q ∈ locus a.poly param, π (affine q) = q.1
  infinity_proj : ∀ q ∈ locus a.reciprocalFamily param, π (infinity q) = q.1
  glue : ∀ b x y, x ≠ 0 → y^2 = a.poly (param b) x →
    affine (b,x,y) = infinity (b,x⁻¹,y/x^3)
  cover : ∀ t : T, t ∈ affine '' locus a.poly param ∪ infinity '' locus a.reciprocalFamily param

namespace Cover
variable {a} {param : B → ℂ} {T : Type} [TopologicalSpace T] (c : Cover a param T)

theorem surjective : Function.Surjective c.π := by
  intro b
  exact ⟨c.infinity (b,0,0),c.infinity_proj _ (by
    change (0:ℂ)^2 = a.reciprocalFamily (param b) 0
    simp [reciprocalFamily])⟩

theorem glue_reverse (b : B) (u v : ℂ) (hu : u ≠ 0) (hv : v^2 = a.reciprocalFamily (param b) u) :
    c.infinity (b,u,v) = c.affine (b,u⁻¹,v/u^3) := by
  rw [c.glue _ _ _ (inv_ne_zero hu) (a.from_reciprocal _ _ _ hu hv), inv_inv,
    show v/u^3/(u⁻¹)^3 = v by field_simp]

private theorem inv_small {x : ℂ} (h : 1 < ‖x‖) : ‖x⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ h.le

theorem preimage (K : Set B) :
    c.π ⁻¹' K = c.affine '' piece a.poly param K ∪
      c.infinity '' piece a.reciprocalFamily param K := by
  ext t
  constructor
  · intro ht
    change c.π t ∈ K at ht
    rcases c.cover t with ⟨⟨b,x,y⟩,h,rfl⟩|⟨⟨b,u,v⟩,h,rfl⟩
    · rw [c.affine_proj _ h] at ht
      rcases le_or_gt ‖x‖ 1 with s|s
      · exact Or.inl ⟨_,⟨ht,s,h⟩,rfl⟩
      · have hx := norm_pos_iff.mp (zero_lt_one.trans s)
        exact Or.inr ⟨(b,x⁻¹,y/x^3),⟨ht,inv_small s,a.to_reciprocal _ _ _ hx h⟩,
          (c.glue b x y hx h).symm⟩
    · rw [c.infinity_proj _ h] at ht
      rcases le_or_gt ‖u‖ 1 with s|s
      · exact Or.inr ⟨_,⟨ht,s,h⟩,rfl⟩
      · have hu := norm_pos_iff.mp (zero_lt_one.trans s)
        exact Or.inl ⟨(b,u⁻¹,v/u^3),⟨ht,inv_small s,a.from_reciprocal _ _ _ hu h⟩,
          (c.glue_reverse b u v hu h).symm⟩
  · rintro (⟨q,hq,rfl⟩|⟨q,hq,rfl⟩)
    · rw [mem_preimage,c.affine_proj _ hq.2.2]
      exact hq.1
    · rw [mem_preimage,c.infinity_proj _ hq.2.2]
      exact hq.1

theorem compact_preimage (hp : Continuous param) {K : Set B} (hK : IsCompact K) :
    IsCompact (c.π ⁻¹' K) := by
  have f : Continuous (Function.uncurry a.poly) := by unfold Function.uncurry poly; fun_prop
  have g : Continuous (Function.uncurry a.reciprocalFamily) := by
    unfold Function.uncurry reciprocalFamily; fun_prop
  rw [c.preimage]
  exact ((compact_piece f hp hK).image_of_continuousOn
    (c.affine_cont.mono fun _ h => h.2.2)).union
    ((compact_piece g hp hK).image_of_continuousOn
      (c.infinity_cont.mono fun _ h => h.2.2))

theorem proper [T2Space B] [WeaklyLocallyCompactSpace B] (hp : Continuous param) :
    IsProperMap c.π := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨c.cont,?_,fun _ => c.compact_preimage hp isCompact_singleton⟩
  intro s hs
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro b hb
  obtain ⟨K,hK,hbK⟩ := exists_compact_mem_nhds b
  have closed : IsClosed (c.π '' s ∩ K) := by
    rw [← image_inter_preimage]
    exact (((c.compact_preimage hp hK).inter_left hs).image c.cont).isClosed
  have hn : b ∈ (c.π '' s ∩ K)ᶜ := fun h => hb h.1
  exact mem_of_superset (inter_mem hbK (closed.isOpen_compl.mem_nhds hn))
    fun _ h j => h.2 ⟨j,h.1⟩

#print axioms proper
#print axioms surjective
end Cover
end
end Bolza.PC.Wide.Parameters
