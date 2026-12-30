import MOrder

/-! The open interval between consecutive directed times misses
every lift of every crossing, including translates from other laps. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 38000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
  {a : Anchored D} {g c q : Mark.L} {rank : ℕ → ℕ} {B : Connector D c rank}

namespace Joint
variable {t p k : ℕ} {w : Mark.L} {f : ℕ → ℝ}

def leftTime (w : Mark.L) (k : ℕ) (e : ℤ) (L z : ℝ) :=
  if k = w.headD 0 then z - e*L else z

theorem Before.clear {L : ℝ} (h : Before w f p k)
    (hp : p ∈ w) (hk : k ∈ w) (head : f (w.headD 0) = 0)
    (box : ∀ i ∈ w, f i ∈ Set.Ico 0 L) {i : ℕ} (hi : i ∈ w) (z : ℤ) :
    f i + z*L ∉ Set.Ioo (leftTime w k 1 L (f p)) (f k) := by
  obtain ⟨p₀,_⟩ := box _ hp
  obtain ⟨_,k₁⟩ := box _ hk
  obtain ⟨i₀,i₁⟩ := box _ hi
  have pos := i₀.trans_lt i₁
  rintro ⟨a,b⟩
  unfold Before at h
  unfold leftTime at a
  by_cases e : k = w.headD 0
  · rw [if_pos e,Int.cast_one,one_mul] at a
    rw [if_pos e] at h
    rw [e,head] at b
    rcases le_or_gt 0 z with d|d
    · have zk := mul_nonneg (show (0:ℝ) ≤ z by exact_mod_cast d) pos.le
      linarith
    · have zk := mul_le_mul_of_nonneg_right
        (show (z:ℝ) ≤ -1 by exact_mod_cast (show z ≤ -1 by omega)) pos.le
      linarith only [a,h.2 i hi,zk]
  · rw [if_neg e] at a h
    rcases lt_trichotomy z 0 with d|d|d
    · have zk := mul_le_mul_of_nonneg_right
        (show (z:ℝ) ≤ -1 by exact_mod_cast (show z ≤ -1 by omega)) pos.le
      linarith only [a,zk,i₁,p₀]
    · simp only [d,Int.cast_zero,zero_mul,add_zero] at a b
      exact (not_le.mpr a) (h.2 i hi b)
    · have zk := mul_le_mul_of_nonneg_right
        (show (1:ℝ) ≤ z by exact_mod_cast (show 1 ≤ z by omega)) pos.le
      linarith only [b,zk,i₀,k₁]

theorem support (n : Primitive.Named g c q) (m : Match C.surface g c q rank)
    (ht : t ∈ g) (tc : t ∉ c) {i : ℕ} (hi : i ∈ c) {r s : ℝ}
    (e : C.path (rank t) r = C.path (rank i) s) : i ∈ itineraryOf c t := by
  have hg := (layoutFacts m.layout).2.2.1 hi
  have ne : rank t ≠ rank i := fun z => tc ((m.inject ht hg z).symm ▸ hi)
  have nz := (C.surface.incidence _ _ ne).mpr ⟨r,s,e⟩
  change 0 < C.surface.meet (rank t) (rank i) at nz
  by_contra miss
  rw [m.meets _ ht _ hg,←(routeFacts n).2.2 _ ht tc _ hi,
    ((Strip.check n).1 (circuitOf c t)).2.2 _ hi miss] at nz
  exact (by decide : ¬0 < Int.natAbs 0) nz

theorem first_residue {i j : ℕ} (h : C.surface.meet i j = 1)
    {r s : ℝ} (e : C.path i r = C.path j s) :
    r = (C.cross i j).1 + (laps C i r : ℝ) * l i := by
  have hi := C.positiveLength i
  have hj := C.positiveLength j
  have v : (toIcoMod hi 0 r, toIcoMod hj 0 s) ∈ C.toFamily.pairs i j := by
    apply C.toFamily.mem.mpr
    refine ⟨(C.center h).1, toIcoMod_mem_Ico' hi r, toIcoMod_mem_Ico' hj s, ?_⟩
    exact ((C.primitive i).sub_zsmul_eq _).trans (e.trans ((C.primitive j).sub_zsmul_eq _).symm)
  have w := C.toFamily.mem.mpr (C.center h)
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp ((C.card i j).symm.trans h)
  rw [hx,Finset.mem_singleton] at v w
  rw [w,←v]
  exact (by simpa only [laps,zsmul_eq_mul] using (toIcoMod_add_toIcoDiv_zsmul hi 0 r).symm)

theorem time_laps (n : Primitive.Named g c q) (m : Match C.surface g c q rank)
    (ht : t ∈ g) (tc : t ∉ c) {i : ℕ} (hi : i ∈ c) {r s : ℝ}
    (hit : C.path (rank t) r = C.path (rank i) s) (e : ℤ) :
    ∃ z : ℤ, r = whenAt C rank c t e i + z * l (rank t) := by
  have eq := first_residue (Transit.hit n m ht tc (support n m ht tc hi hit)) hit
  unfold whenAt unwrap
  dsimp only
  split
  · refine ⟨laps C (rank t) r - e,?_⟩
    rw [Int.cast_sub]
    linarith only [eq]
  · exact ⟨_,eq⟩

#print axioms Before.clear
#print axioms time_laps
end Joint
end
end Klein.Pants.Weave.Paving
