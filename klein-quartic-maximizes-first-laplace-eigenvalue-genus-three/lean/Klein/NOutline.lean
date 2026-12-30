import NInner

/-! # The boundary polygons of three crossing curves
The three boundary circuits of a neighbourhood of three curves that cross pairwise once
are polygons with three, three and six edges. `Outline` states the textbook facts about
them, and `Outline.polygons` derives the data used in the comparison. -/
namespace Klein.Pants.Weave.Paving
open Primitive Primitive.Lifted Darts Darts.Project Darts.Strip Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

attribute [local instance] Sheets.grp

variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface} {a : Anchored D} {i j k : ℕ}

/-- The arcs that follow `y` when every corner is turned to the same side. -/
def circuitFrom (m : Marks C i j k) (d : Bool) (y : Arc) (t : ℕ) : Arc := (m.after d)^[t] y

theorem circuit_next (m : Marks C i j k) (d : Bool) (y : Arc) (t : ℕ) :
    circuitFrom m d y (t+1) = m.after d (circuitFrom m d y t) := Function.iterate_succ_apply' _ _ _

theorem short_list : ∀ (q : Code) (b : Bool),
    (List.ofFn fun t : Fin 3 => (next q (hand q))^[t.val] (0,b)) = A q (hand q) b ∧ (next q (hand q))^[3] (0,b) = (0,b) := by
  decide +kernel

theorem long_list : ∀ q : Code,
    (List.ofFn fun t : Fin 6 => (next q (!hand q))^[t.val] (0,false)) = (H q (hand q)).reverse ∧
      (next q (!hand q))^[6] (0,false) = (0,false) := by
  decide +kernel

variable (m : Marks C i j k)

theorem short_circuit (b : Bool) :
    (List.ofFn fun t : Fin 3 => circuitFrom m m.faceDir (0,b) t.val) = m.tri b ∧ circuitFrom m m.faceDir (0,b) 3 = circuitFrom m m.faceDir (0,b) 0 := by
  have h := short_list m.code b
  rw [show hand m.code = m.faceDir from sameHand _ _] at h
  exact h

theorem long_circuit :
    (List.ofFn fun t : Fin 6 => circuitFrom m (!m.faceDir) (0,false) t.val) = m.six.reverse ∧
      circuitFrom m (!m.faceDir) (0,false) 6 = circuitFrom m (!m.faceDir) (0,false) 0 := by
  have h := long_list m.code
  rw [show hand m.code = m.faceDir from sameHand _ _] at h
  exact h

theorem along_element (a : Anchored D) (x : ℕ → Arc) (n : ℕ) : along m a x n = a.element m (List.ofFn fun t : Fin n => x t.val) := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [along,h,List.ofFn_succ',List.concat_eq_append]
    change _ = ((List.map (a.sheets.step m) (_ ++ [_])).prod : D.Γ)
    rw [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton]
    rfl

/-- Textbook facts on the boundary circuits of a neighbourhood of three curves that
cross pairwise once.

* `disk`: a contractible circuit with six edges bounds an embedded hexagon. Its area is
  the angle defect by Gauss and Bonnet, and at most that of the regular hexagon with the
  same perimeter.
* `rim`: a circuit is a simple closed curve. If it is essential, it is freely homotopic
  to a simple closed geodesic, traversed once.

That this geodesic lies on the inner side of the circuit is proved in `NInner`. -/
structure Outline (a : Anchored D) (m : Marks C i j k) : Prop where
  disk : (∀ b, a.element m (m.tri b) ≠ 1) → a.element m m.six.reverse = 1 →
    0 < m.rotations (!m.faceDir) m.six.reverse-2*π ∧
      m.rotations (!m.faceDir) m.six.reverse-2*π ≤ Fan.regular (m.six.reverse.map m.width).sum
  rimShort : ∀ b, a.element m (m.tri b) ≠ 1 →
    C.surface.simple (D.root (a.element m (m.tri b))) ∧ (D.laps (a.element m (m.tri b))).natAbs = 1
  rimLong : a.element m m.six.reverse ≠ 1 →
    C.surface.simple (D.root (a.element m m.six.reverse)) ∧ (D.laps (a.element m m.six.reverse)).natAbs = 1

theorem border_of (m : Marks C i j k) (side : Bool) (w : List Arc) (n : ℕ) [NeZero n]
    (disk : a.element m w = 1 → ∃ f : Fan n (m.rotations side w), n = 6 → 0 < f.area ∧ f.area ≤ Fan.regular (w.map m.width).sum)
    (rim : a.element m w ≠ 1 → C.surface.simple (D.root (a.element m w)) ∧ (D.laps (a.element m w)).natAbs = 1)
    (frames : a.element m w ≠ 1 → Nonempty (Lifts m side w n (D.length (a.element m w)))) :
    Border a.sheets m side w n (a.index m w) where
  disk e := ⟨(a.trivial m w).mp e,disk ((a.trivial m w).mp e)⟩
  essential b e := by
    obtain ⟨h,rfl⟩ := (a.read m w).mp e
    obtain ⟨s,k⟩ := rim h
    obtain ⟨r⟩ := frames h
    obtain ⟨z,q⟩ := D.power (a.element m w)
    have len : D.length (a.element m w) = l (D.root (a.element m w)) := by rw [D.period,k,Nat.cast_one,one_mul]
    rw [len] at r
    refine ⟨s,⟨z,?_⟩,⟨r.polygon.sides⟩⟩
    rcases Int.natAbs_eq_natAbs_iff.mp (k.trans rfl : _ = (1:ℤ).natAbs) with t|t
    · left; rw [t,zpow_one] at q; exact q
    · right; rw [t,zpow_neg,zpow_one] at q; exact q

variable {m} in
theorem Outline.triangle (J : Frames a) (simple : ∀ t, C.surface.simple (car m t)) (P : Outline a m) (b : Bool) : Border a.sheets m m.faceDir (m.tri b) 3 (a.small m b) := by
  refine border_of m _ _ 3 (fun e => (triangle_fan m J b e).elim fun f => ⟨f,fun z => absurd z (by norm_num)⟩) (P.rimShort b) fun e => ?_
  obtain ⟨u,v⟩ := short_circuit m b
  have := lifts_exist m J m.faceDir _ 3 (circuit_next m _ _) v (inner_short m J simple _ (circuit_next m _ _) v (by rw [along_element,u]; exact e))
  rwa [along_element,u] at this

variable {m} in
theorem Outline.hexagon (J : Frames a) (simple : ∀ t, C.surface.simple (car m t)) (P : Outline a m) (h : ∀ b, a.small m b ≠ none) :
    Border a.sheets m (!m.faceDir) m.six.reverse 6 (a.large m) := by
  have h' : ∀ b, a.element m (m.tri b) ≠ 1 := fun b x => h b ((a.trivial _ _).mpr x)
  refine border_of m _ _ 6 (fun e => ?_) P.rimLong fun e => ?_
  · obtain ⟨p,q⟩ := P.disk h' e
    let f : Fan 6 (m.rotations (!m.faceDir) m.six.reverse) :=
      ⟨fun _ => (6*π-m.rotations (!m.faceDir) m.six.reverse)/4,fun _ => by dsimp only; linarith [pi_pos],by simp; ring⟩
    have z := f.defect (by decide)
    exact ⟨f,fun _ => ⟨z ▸ p,z ▸ q⟩⟩
  · obtain ⟨u,v⟩ := long_circuit m
    have := lifts_exist m J (!m.faceDir) _ 6 (circuit_next m _ _) v (inner_long m J simple _ (circuit_next m _ _) v rfl (by rw [along_element,u]; exact e))
    rwa [along_element,u] at this

#print axioms Outline.triangle
#print axioms Outline.hexagon
end
end Klein.Pants.Weave.Paving
