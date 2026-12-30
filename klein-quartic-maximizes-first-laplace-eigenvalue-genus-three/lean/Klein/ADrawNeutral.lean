import ADrawRoute

/-! Winding around disjoint cuffs cannot alter the intersection of
a circuit with another cuff. After cancellation, the pairing with
a suffix provides the individual stem potential. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 34000

variable {l : ℕ → ℝ} {rank : ℕ → ℕ} {c g q : Mark.L} {x : Point}
  {C : Cycles l} {D : Weave.Deck C.surface}
  {B : Connector D c rank} {T : Tracks C.surface c q rank} {z : Coding D} {t j : ℕ}

namespace Connector
variable (B : Connector D c rank)
  (m : Match C.surface g c q rank) (n : Primitive.Named g c q)

include m in
theorem perpendicular {p u : ℕ} (hp : p ∈ c) (hu : u ∈ c) :
    form (C.v (rank p)) (B.side u) = 0 := by
  obtain ⟨_,_,sub,_,v,_⟩ := layoutFacts m.layout
  have nc : cross p u = false := by
    simpa using List.all_eq_true.mp (List.all_eq_true.mp v p hp) u hu
  have h : C.surface.meet (rank p) (rank u) = 0 := by
    rw [m.meets _ (sub hp) _ (sub hu),if_neg (by simp [nc])]
  have y := C.surface.absolute (le_trans (le_of_eq h) (by decide))
  have r : form (C.v (rank p)) (C.v (rank u)) = 0 :=
    Int.natAbs_eq_zero.mp (y.trans h)
  change form (C.v (rank p)) (B.dir u • C.v (rank u)) = 0
  rw [map_zsmul,r,smul_zero]

include m in
theorem noTwist (j : ℕ) (k : Lift) (p : ℕ) (hp : p ∈ c) (v : Mark.L) (h : v ⊆ c) :
    form (D.ab (route (B.segmentAt j k) v)) (B.side p) =
      form (D.ab (route (B.segment j) v)) (B.side p) := by
  induction v with
  | nil => rfl
  | cons u r ih =>
    obtain ⟨hu,hr⟩ := List.cons_subset.mp h
    rw [rCons,rCons,D.ab_mul,D.ab_mul (B.segment j u),segmentAt,D.ab_mul]
    rw [map_add,map_add,map_add,AddMonoidHom.add_apply,AddMonoidHom.add_apply,
      AddMonoidHom.add_apply,ih hr]
    rw [D.ab_power,collar,D.ab_power,D.ab_conj,D.ab_power,
      show D.ab (D.axis (rank u)) = C.v (rank u) from D.axial _]
    simp only [map_zsmul,app_z,B.perpendicular m hu hp,smul_zero,zero_add]

def potential (j t : ℕ) (w : Mark.L) :=
  form (D.ab (route (B.segment j) w)) (B.side t) -
    if t ∈ w then flow c j t else 0

def stemsOf (n : Primitive.Named g c q) (read : ∀ j < 7, ∀ t ∈ c, form (D.ab (B.start j)) (B.side t) = flow c j t) :
    B.Stems where
  pos := B.potential
  returnTo j hj t ht := by
    have absent := ((Strip.check n).1 ⟨j,hj⟩).2.2
    have e := read j hj t ht
    unfold start at e
    rw [potential,potential,e]
    by_cases h : t ∈ slots c j
    · simp [h,route,Deck.ab]
    · simp [h,absent t ht h,route,Deck.ab]
  cross j hj t _ b p r w := by
    have nd := ((Strip.check n).1 ⟨j,hj⟩).1
    change (slots c j).Nodup at nd
    rw [w] at nd
    have k := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
    dsimp only
    rw [potential,potential,rCons,D.ab_mul,map_add,AddMonoidHom.add_apply]
    by_cases e : p = t
    · subst t
      simp only [List.mem_cons_self,if_true,k,if_false]
      ring
    · simp only [List.mem_cons,Ne.symm e,false_or,if_neg e]
      ring

#print axioms noTwist
#print axioms stemsOf
end Connector
end
end Klein.Pants.Weave.Paving
