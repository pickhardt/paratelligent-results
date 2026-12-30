import LBStep
/-! # A spanning tree of the 336 triangles

Each byte records four times its level plus the side towards
the base triangle. We only need the level to decrease. -/
namespace Klein.Stability.Tiles.Atlas
open Klein.Column
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

def code (i : Face) :=
  (0x121a221a120a0a30393031383841342c353434343d38303930303938343d2c3534353c0e161e1e160e0634382c28190d302431221e342d282a2624392922262d28341a1e2c293538142d31343908043d383e3809402428211536312a262c301c2e1c32252032252034212a2e353122262c21101c2d293c3a0c3d3a3638112c30291d2e382e24281c28323225183a361432361d202c192d212d292a2e32182435313e14363a363a192a21252e30342420242032363a3e14292d102824193a36152e25292529323532201c2e391c363a3e321819252c283c322c282a2e2c181c212e1832362e1d301c2132312a262d311d3a2d31201436153e32363a101d24283c3a1122262d203430202a2e24293624292a262538392528221e353e382d29180c0d343a3e3908152c303430111e35282c381a262c313528221e2d302c31221634312d301a0c3538353110053c423c4100 : ℕ) / 256^i.val % 256
def level (i : Face) := code i / 4
def parentWall (i : Face) : Wall := ⟨code i % 4 % 3,Nat.mod_lt _ (by decide)⟩
def parent (i : Face) := reflect true (parentWall i) i

set_option maxHeartbeats 170000000 in
theorem descent : ∀ i : Face, i = 0 ∨ level (parent i) < level i := by decide +kernel

theorem path (P : Face → Prop) (r : P 0)
    (s : ∀ w i, P i → P (reflect true w i)) (i : Face) : P i := by
  suffices a : ∀ n, ∀ j, level j ≤ n → P j from a _ i le_rfl
  intro n
  induction n with
  | zero =>
    intro j h
    rcases descent j with rfl|k
    · exact r
    · omega
  | succ n ih =>
    intro j h
    rcases descent j with rfl|k
    · exact r
    · have u := s (parentWall j) _ (ih (parent j) (by omega))
      rwa [parent,reflect_twice] at u

#print axioms path

end
end Klein.Stability.Tiles.Atlas

