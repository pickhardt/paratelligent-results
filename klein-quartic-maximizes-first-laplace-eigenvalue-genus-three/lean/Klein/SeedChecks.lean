import FourRun0
import FourRun1
import FourRun2
import FourRun3
import FourRun4
import FourRun5
import FourRun6
import FourRun7
import FourRun8
import FourRun9
import FiveRun0
import FiveRun1
import FiveRun2
import FiveRun3
import FiveRun4
import FiveRun5
import FiveRun6
import FiveRun7
import SixRun0
import SixRun1
import SixRun2
import SixRun3
import SixRun4
import SixRun5
import SixRun6
import SixRun7
import SixRun8
import ThreeSeeds
import FourSeeds
import FiveSeeds
import SixProof
namespace Klein.Six
open Search
set_option maxHeartbeats 4000000

def Done (r : Nat) (cap : Bool) (u : L) (ws : List L) :=
  ∀ w ∈ ws, (u ++ w).Nodup ∧ close r cap (u ++ w) = true

theorem threeDone (z : Bool) : Done 3 false (Three.base3 z) (Three.triples z) := by
  intro w hw
  cases z
  · simp [Three.triples,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨by decide,trio4⟩
    · exact ⟨by decide,trio5⟩
    · exact ⟨by decide,trio6⟩
    · exact ⟨by decide,trio7⟩
    · exact ⟨by decide,trio8⟩
    · exact ⟨by decide,trio9⟩
  · simp [Three.triples,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact ⟨by decide,trio0⟩
    · exact ⟨by decide,trio1⟩
    · exact ⟨by decide,trio2⟩
    · exact ⟨by decide,trio3⟩
theorem fourDone (z : Bool) : Done 4 false (Four.base4 z) (Four.triples z) := by
  intro w hw
  cases z
  · simp [Four.triples,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl
    · exact ⟨by decide,quad3⟩
    · exact ⟨by decide,quad4⟩
    · exact ⟨by decide,quad5⟩
    · exact ⟨by decide,quad6⟩
    · exact ⟨by decide,quad7⟩
  · simp [Four.triples,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl
    · exact ⟨by decide,quad0⟩
    · exact ⟨by decide,quad1⟩
    · exact ⟨by decide,quad2⟩
theorem fiveDone  : Done 5 false (Five.base5) (Five.triples) := by
  intro w hw
  · simp [Five.triples,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact ⟨by decide,seed0⟩
    · exact ⟨by decide,seed1⟩
    · exact ⟨by decide,seed2⟩
    · exact ⟨by decide,seed3⟩
theorem cappedFiveDone  : Done 5 true (Five.base5) (Five.pairs) := by
  intro w hw
  · simp [Five.pairs,List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl
    · exact ⟨by decide,seed4⟩
    · exact ⟨by decide,seed5⟩
    · exact ⟨by decide,seed6⟩
    · exact ⟨by decide,seed7⟩
    · exact ⟨by decide,seed8⟩
end Klein.Six
