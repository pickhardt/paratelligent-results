import UStar
import UStarReduce
import UNear

/-! Fold a neighborhood into the chambers incident at a given point.
Only walls through that point are available. A small invariant ball
keeps all the other inequalities strict. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Symmetry.Canonical ComplexColumn
open Symmetry.Projective
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 29000

open Hurwitz _root_.Metric
namespace DeckFrame

theorem fold_near {z : ℂ} (hz : z ∈ sector) (i : Symmetry.G)
    (V : Set ℂ) (v : V ∈ 𝓝 z) :
    ∀ᶠ y in 𝓝 (place i z), ∃ j, Star z i j ∧ ∃ t ∈ sector ∩ V, Related gamma (place j t) y := by
  let x := swap z
  have m : x ∈ region := (sector_iff hz.1).mp hz
  obtain ⟨U,o,red⟩ := star_reduce m
  have co : ContinuousAt swap x :=
    swap_cont.continuousAt (isOpen_ball.mem_nhds (by simpa [mem_ball] using m.1))
  have vv : V ∈ 𝓝 (swap x) := by rwa [show swap x = z from swap_involution hz.1]
  obtain ⟨r,hr,sub⟩ := exists_close m.1 _ (Filter.inter_mem o (co.preimage_mem_nhds vv))
  have f : ContinuousAt (fun y => (frame i).inv.atZ (conj y)) (place i z) :=
    ((frame i).inv.at_cont (by simpa using place_in i hz.1)).comp Complex.continuous_conj.continuousAt
  have q : (frame i).inv.atZ (conj (place i z)) = x := by
    rw [place_at i hz.1,starRingEnd_self_apply,(frame i).reverse (swap_maps hz.1)]
  have s : {w : ℂ | ‖w‖ < 1 ∧ closeDisk x w r} ∈ 𝓝 ((frame i).inv.atZ (conj (place i z))) := by
    rw [q]
    exact close_nhds m.1 hr
  have o' : ball (0:ℂ) 1 ∈ 𝓝 (place i z) := isOpen_ball.mem_nhds (by simpa [mem_ball] using place_in i hz.1)
  filter_upwards [f.preimage_mem_nhds s,o'] with y hy small
  let E := fun j => {w : ℂ | ‖w‖ < 1 ∧ closeDisk x w r ∧ Star z i j ∧
    Related gamma ((frame j).atZ w) (conj y)}
  have nonempty : (⋃ j, E j).Nonempty := by
    have sm : ‖conj y‖ < 1 := by simpa [mem_ball] using small
    refine ⟨(frame i).inv.atZ (conj y),Set.mem_iUnion.mpr ⟨i,hy.1,hy.2,Relation.EqvGen.refl _,?_⟩⟩
    rw [(frame i).forward sm]
    exact orbit_refl _
  have low : ∃ w ∈ ⋃ j, E j, ∀ t ∈ ⋃ j, E j, ‖w‖ ≤ ‖t‖ := by
    refine least_orbit E (fun _ _ h => h.1) ?_ nonempty
    rintro j w ⟨hw,_,_,p⟩ t ⟨ht,_,_,b⟩ _
    have h := (frame j).inv.normal ((frame j).maps hw)
      (orbit_trans ((frame j).maps hw) p (orbit_symm ((frame j).maps ht) b))
    rwa [(frame j).reverse hw,(frame j).reverse ht] at h
  have sU : (⋃ j, E j) ⊆ U := by
    intro w h
    obtain ⟨j,e⟩ := Set.mem_iUnion.mp h
    exact (sub w e.1 e.2.1).1
  have size : ∀ w ∈ ⋃ j, E j, ‖w‖ < 1 := by
    intro w h
    obtain ⟨j,e⟩ := Set.mem_iUnion.mp h
    exact e.1
  have keep (n : Fin 3) (hn : (wall n).atZ x = x) :
      ∀ w ∈ ⋃ j, E j, (wall n).atZ w ∈ ⋃ j, E j := by
    intro w h
    obtain ⟨j,hw,d,l,b⟩ := Set.mem_iUnion.mp h
    refine Set.mem_iUnion.mpr ⟨Atlas.reflect false n j,(wall n).maps hw,
      close_wall n m.1 hw hn d,Relation.EqvGen.trans _ _ _ l
        (Relation.EqvGen.rel _ _ ⟨n,(wall_iff n hz.1).mp hn,rfl⟩),?_⟩
    exact orbit_trans ((frame _).maps ((wall n).maps hw)) (step j n hw) b
  obtain ⟨w,h,hreg⟩ := red _ sU size low keep
  obtain ⟨j,hw,d,l,b⟩ := Set.mem_iUnion.mp h
  refine ⟨j,l,swap w,⟨(sector_iff (swap_maps hw)).mpr (by rwa [swap_involution hw]),
    (sub w hw d).2⟩,?_⟩
  rw [place_at _ (swap_maps hw),swap_involution hw]
  simpa only [starRingEnd_self_apply] using orbit_conj ((frame j).maps hw) b

#print axioms fold_near
end DeckFrame
end
end Klein.Stability.Tiles.Triangulation
