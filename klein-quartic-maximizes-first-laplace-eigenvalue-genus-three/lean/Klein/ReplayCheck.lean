import ReplayRows
import ReplayDual
import TreeReplay

/-! Each accepted plan gives seven genuine proofs of the original real-valued
subdivision predicate. No condition on the origin of the proposed data is needed. -/
namespace Klein.Play
open Klein.Box hiding Region
set_option maxHeartbeats 2200000

theorem good (m : Fin 12) (hm : m.val ∈ Tetra.representatives) (d : (0:Fin 12) ≠ m) :
    verifier.Valid (Tetra.chart 0 m d) Region.Fits := by
  refine ⟨Region.initial,fun _ _ h => h.split,fun _ _ h => h.accept,?_⟩
  intro u b h w e
  change reject u w = true at e
  unfold reject at e
  obtain ⟨g,cut⟩ := (Bool.and_eq_true _ _).mp e
  refine cuts_sound h g ?_ cut m hm d
  exact circuit_has h.center h.radius (hyp_has h.center) (h.positive g)

theorem sound {s : String} (e : replayText s = true) : Tetra.Seven := by
  unfold replayText at e
  split at e
  · contradiction
  · exact fun m hm d => Machine.sound (good m hm d) e

theorem concrete : Tetra.Seven := sound accepted

#print axioms good
#print axioms concrete
end Klein.Play
