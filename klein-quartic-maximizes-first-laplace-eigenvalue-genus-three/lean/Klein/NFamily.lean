import NAltitude

/-! # The orbit of two hexagons
A group acts by isometries. The products of the first seam reflection
with the other two are group elements. Then every tile reached by
reflections is a translate of one of the first two tiles. -/
namespace Klein.Hex
open Real Filter Topology
noncomputable section

/-- A linear isometry of the ambient space. -/
structure Iso where
  L : Sp →ₗ[ℝ] Sp
  inner : ∀ p q, lo (L p) (L q) = lo p q

theorem flip_eq (s n : Sp) : flip s n = n + (2*lo n s) • s := by
  ext <;> simp [flip]

theorem Iso.flip (f : Iso) (s n : Sp) : f.L (flip s n) = Hex.flip (f.L s) (f.L n) := by
  rw [flip_eq,flip_eq,map_add,map_smul,f.inner]

theorem flip_twice {s : Sp} (h : lo s s = -1) (n : Sp) : flip s (flip s n) = n := by
  have e : lo (flip s n) s = -lo n s := by rw [lo_flip,h]; ring
  rw [flip_eq,e,flip_eq]
  module

def Tile.move (f : Iso) (T : Tile) : Tile := ⟨fun c => f.L (T.cuff c),fun i => f.L (T.seam i)⟩

theorem move_turn (f : Iso) (T : Tile) (i : Fin 3) : (T.move f).turn i = (T.turn i).move f := by
  ext1 <;> funext k <;> exact (f.flip _ _).symm

theorem Tile.Ok.move {T : Tile} (h : T.Ok) (f : Iso) : (T.move f).Ok := by
  constructor <;> intros <;> simp only [Tile.move,f.inner]
  · exact h.cuff _
  · exact h.seam _
  · exact h.square _ _ ‹_›
  · exact h.high _ _ ‹_›
  · exact h.wide _ _ ‹_›

variable {Γ : Type} [Group Γ] (R : Γ → Iso)

/-- An action together with the two rotations around a pair of tiles. -/
structure Rolls (T : Tile) (A B : Γ) : Prop where
  one : ∀ v, (R 1).L v = v
  mul : ∀ g h v, (R (g*h)).L v = (R g).L ((R h).L v)
  first : ∀ v, (R A).L v = flip (T.seam 1) (flip (T.seam 0) v)
  second : ∀ v, (R B).L v = flip (T.seam 2) (flip (T.seam 0) v)

variable {R} {T : Tile} {A B : Γ}

theorem Rolls.moves (r : Rolls R T A B) (g h : Γ) (U : Tile) :
    (U.move (R h)).move (R g) = U.move (R (g*h)) := by
  ext1 <;> funext k <;> exact (r.mul _ _ _).symm

theorem Rolls.unmoved (r : Rolls R T A B) (U : Tile) : U.move (R 1) = U := by
  ext1 <;> funext k <;> exact r.one _

theorem Rolls.inverse (r : Rolls R T A B) {g : Γ} {u v : Sp} (h : (R g).L u = v) :
    (R g⁻¹).L v = u := by rw [←h,←r.mul,inv_mul_cancel,r.one]

/-- Which element carries the second tile through seam i. -/
def pick (A B : Γ) (i : Fin 3) : Γ := if i = 0 then 1 else if i = 1 then A else B

theorem Rolls.pick (r : Rolls R T A B) (ok : T.Ok) (i : Fin 3) (v : Sp) :
    (R (pick A B i)).L v = flip (T.seam i) (flip (T.seam 0) v) := by
  fin_cases i
  · exact (r.one v).trans (flip_twice (ok.seam 0) v).symm
  · exact r.first v
  · exact r.second v

theorem Rolls.front (r : Rolls R T A B) (ok : T.Ok) (i : Fin 3) :
    T.turn i = (T.turn 0).move (R (Hex.pick A B i)) := by
  ext1 <;> funext k <;>
    exact ((r.pick ok i _).trans (congrArg _ (flip_twice (ok.seam 0) _))).symm

theorem Rolls.rear (r : Rolls R T A B) (ok : T.Ok) (i : Fin 3) :
    (T.turn 0).turn i = T.move (R (Hex.pick A B i)⁻¹) := by
  have main (v : Sp) : flip (flip (T.seam 0) (T.seam i)) (flip (T.seam 0) v) =
      (R (Hex.pick A B i)⁻¹).L v := by
    symm
    apply r.inverse
    rw [r.pick ok]
    have e : flip (flip (T.seam 0) (T.seam i)) (flip (T.seam 0) v) =
        flip (T.seam 0) (flip (T.seam i) v) := by
      rw [flip_eq (flip (T.seam 0) (T.seam i)),flip_flip (ok.seam 0),flip_eq (T.seam i) v]
      simp only [flip_eq (T.seam 0)]
      rw [show lo (v+(2*lo v (T.seam i))•T.seam i) (T.seam 0) =
        lo v (T.seam 0)+2*lo v (T.seam i)*lo (T.seam i) (T.seam 0) by unfold lo; simp; ring]
      module
    rw [e,flip_twice (ok.seam 0),flip_twice (ok.seam i)]
  ext1 <;> funext k <;> exact main _

/-- Translates of the two tiles by elements of a set. -/
def Orbit (R : Γ → Iso) (T : Tile) (H : Subgroup Γ) (U : Tile) : Prop :=
  ∃ g ∈ H, U = T.move (R g) ∨ U = (T.turn 0).move (R g)

theorem Orbit.turn {H : Subgroup Γ} (r : Rolls R T A B) (ok : T.Ok) {U : Tile}
    (h : Orbit R T H U) (i : Fin 3) (hi : Hex.pick A B i ∈ H) : Orbit R T H (U.turn i) := by
  obtain ⟨g,hg,rfl|rfl⟩ := h
  · refine ⟨g*Hex.pick A B i,H.mul_mem hg hi,Or.inr ?_⟩
    rw [move_turn,r.front ok,r.moves]
  · refine ⟨g*(Hex.pick A B i)⁻¹,H.mul_mem hg (H.inv_mem hi),Or.inl ?_⟩
    rw [move_turn,r.rear ok,r.moves]

theorem Near.orbit (r : Rolls R T A B) (ok : T.Ok) {U V : Tile}
    (h : Orbit R T (Subgroup.zpowers A) U) (n : Near U V) : Orbit R T (Subgroup.zpowers A) V := by
  induction n with
  | base => exact h
  | turn _ i hi ih =>
    refine ih.turn r ok i ?_
    fin_cases i
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers A
    · exact absurd rfl hi

/-- Cuff 1 seen from cuff 0 is a translate along cuff 0. -/
theorem Orbit.second (ok : T.Ok) {H : Subgroup Γ} {U : Tile} (h : Orbit R T H U) :
    ∃ g ∈ H, U.cuff 1 = (R g).L (T.cuff 1) := by
  obtain ⟨g,hg,rfl|rfl⟩ := h
  · exact ⟨g,hg,rfl⟩
  · exact ⟨g,hg,congrArg _ (flip_fix (ok.square 1 0 (by decide)))⟩

/-- Every cuff in the orbit is a translate of the cuff with the same number. -/
theorem Orbit.cuffs (r : Rolls R T A B) (ok : T.Ok) {U : Tile} (h : Orbit R T ⊤ U) (c : Fin 3) :
    ∃ g : Γ, U.cuff c = (R g).L (T.cuff c) := by
  obtain ⟨g,_,rfl|rfl⟩ := h
  · exact ⟨g,rfl⟩
  · by_cases c2 : c = 2
    · subst c
      refine ⟨g*A⁻¹,?_⟩
      rw [r.mul]
      refine congrArg _ (r.inverse ?_).symm
      rw [r.first]
      change flip (T.seam 1) (flip (T.seam 0) (flip (T.seam 0) (T.cuff 2))) = _
      rw [flip_twice (ok.seam 0),flip_fix (ok.square 2 1 (by decide))]
    · refine ⟨g,congrArg _ (flip_fix (ok.square c 0 ?_))⟩
      omega

theorem in_move (f : Iso) (U : Tile) (p : Sp) : (U.move f).In (f.L p) ↔ U.In p := by
  simp only [Tile.In,Tile.move,f.inner]

/-- A geodesic leaving cuff 0 enters the tile or a neighbour of it. -/
theorem begins {T : Tile} {x w : Sp} (ok : T.Ok)
    (c₁ : 0 < lo (T.cuff 1) (go x w 0)) (c₂ : 0 < lo (T.cuff 2) (go x w 0))
    (s₂ : 0 < lo (T.seam 2) (go x w 0)) (s : ∀ i, 0 ≤ lo (T.seam i) (go x w 0))
    (tr : Track x w) (up : ∀ᶠ t in 𝓝[>] 0, 0 < lo (T.cuff 0) (go x w t)) :
    ∃ U, Near T U ∧ U.Enter x w 0 := by
  have later (n : Sp) (h : 0 < lo n (go x w 0)) : ∀ᶠ u in 𝓝[>] 0, 0 < lo n (go x w u) :=
    ((cont n x w).continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  by_cases bad : ∃ i, ∃ u, 0 < u ∧ lo (T.seam i) (go x w 0) = 0 ∧ lo (T.seam i) (go x w u) < 0
  · obtain ⟨i,u,hu,z,neg⟩ := bad
    have i2 : i ≠ 2 := by rintro rfl; exact s₂.ne' z
    refine ⟨T.turn i,.turn .base i i2,?_⟩
    have same (n : Sp) (h : 0 < lo n (go x w 0)) :
        ∀ᶠ u in 𝓝[>] 0, 0 < lo (flip (T.seam i) n) (go x w u) :=
      later _ (by rw [lo_flip,z,mul_zero,add_zero]; exact h)
    refine (eventually_all.mpr fun c => ?_).and (eventually_all.mpr fun j => ?_)
    · fin_cases c
      · change ∀ᶠ u in 𝓝[>] 0, 0 < lo (flip (T.seam i) (T.cuff 0)) (go x w u)
        rw [flip_fix (ok.square 0 i (by omega))]
        exact up
      · exact same _ c₁
      · exact same _ c₂
    · by_cases ij : j = i
      · subst j
        filter_upwards [self_mem_nhdsWithin] with v hv
        change 0 ≤ lo (flip (T.seam i) (T.seam i)) _
        rw [flip_self (ok.seam i)]
        exact (neg_pos.mpr ((crosses z hu neg).1 v hv)).le
      · refine (same _ ((s j).lt_of_ne fun h => ?_)).mono fun _ h => h.le
        have g := tr.gap (ok.seam j) (ok.seam i) h.symm z
        rw [sub_self,cosh_zero] at g
        linarith only [g,ok.wide j i ij,le_abs_self (lo (T.seam j) (T.seam i))]
  · push_neg at bad
    refine ⟨T,.base,(eventually_all.mpr fun c => ?_).and (eventually_all.mpr fun i => ?_)⟩
    · fin_cases c
      · exact up
      · exact later _ c₁
      · exact later _ c₂
    · rcases (s i).eq_or_lt with z|z
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact bad i u hu z.symm
      · exact (later _ z).mono fun _ h => h.le

#print axioms Orbit.turn
#print axioms Orbit.cuffs
#print axioms begins
end
end Klein.Hex
