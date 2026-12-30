import MCut

/-! # A directed clock for the crossings of a non-cuff

Choose the first labelled cuff as the origin of time. Each visited
cuff has a unique time in the half-open period. Different cuffs cannot
occur at the same time, since the corresponding paths are disjoint. -/
namespace Klein.Pants.Weave.Paving.Joint
open Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {l : ℕ → ℝ} {C : Cycles l} {g c q : Mark.L} {rank : ℕ → ℕ}

def clockAt (C : Cycles l) (rank : ℕ → ℕ) (c : Mark.L) (t : ℕ) (e : ℤ) (p : ℕ) : ℝ :=
  e * (whenAt C rank c t e p - (C.cross (rank t) (rank ((itineraryOf c t).headD 0))).1)

theorem clock_head (C : Cycles l) (rank : ℕ → ℕ) (c : Mark.L) (t : ℕ) (e : ℤ) :
    clockAt C rank c t e ((itineraryOf c t).headD 0) = 0 := by
  simp [clockAt,whenAt,unwrap]

theorem clock_range (n : Primitive.Named g c q) (m : Match C.surface g c q rank)
    {t : ℕ} (ht : t ∈ g) (tc : t ∉ c) {e : ℤ} (sg : Mark.Sign e)
    {p : ℕ} (hp : p ∈ itineraryOf c t) :
    clockAt C rank c t e p ∈ Set.Ico 0 (l (rank t)) := by
  have h : (itineraryOf c t).headD 0 ∈ itineraryOf c t := by
    cases w : itineraryOf c t with
    | nil => rw [w] at hp; contradiction
    | cons => simp
  exact one_lap (C.center (Transit.hit n m ht tc h)).2.1
    (C.center (Transit.hit n m ht tc hp)).2.1 sg

theorem clock_inj (n : Primitive.Named g c q) (m : Match C.surface g c q rank)
    {t : ℕ} (ht : t ∈ g) (tc : t ∉ c) {e : ℤ} (sg : Mark.Sign e) :
    Set.InjOn (clockAt C rank c t e) {p | p ∈ itineraryOf c t} := by
  intro p hp r hr eq
  have nz : (e:ℝ) ≠ 0 := by rcases sg with rfl|rfl <;> norm_num
  unfold clockAt at eq
  have same := sub_left_inj.mp (mul_left_cancel₀ nz eq)
  have pHit := crossing n m ht tc hp e
  have rHit := crossing n m ht tc hr e
  rw [same] at pHit
  have pc := ((Strip.check n).1 (circuitOf c t)).2.1 hp
  have rc := ((Strip.check n).1 (circuitOf c t)).2.1 hr
  obtain ⟨_,_,sub,_,dis,_⟩ := layoutFacts m.layout
  have no : cross p r = false := by
    simpa using List.all_eq_true.mp (List.all_eq_true.mp dis p pc) r rc
  have zero : C.surface.meet (rank p) (rank r) = 0 := by
    rw [m.meets _ (sub pc) _ (sub rc),if_neg (by simp [no])]
  apply m.inject (sub pc) (sub rc)
  by_contra ne
  have pos := (C.surface.incidence _ _ ne).mpr ⟨_,_,pHit.symm.trans rHit⟩
  exact (Nat.ne_of_gt pos) zero

#print axioms clock_inj
#print axioms clock_range
#print axioms clock_head
end
end Klein.Pants.Weave.Paving.Joint
