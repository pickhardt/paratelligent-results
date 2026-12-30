import NLine

/-! # Walking through right-angled hexagons
A tile has three cuff normals and three seam normals, all pointing
inward. Seam number i joins the two cuffs other than cuff 2-i. -/
namespace Klein.Hex
open Real Filter Topology
noncomputable section

def flip (s n : Sp) : Sp :=
  (n.1+2*lo n s*s.1,n.2.1+2*lo n s*s.2.1,n.2.2+2*lo n s*s.2.2)

theorem lo_flip (s n p : Sp) : lo (flip s n) p = lo n p + 2*lo n s*lo s p := by
  unfold flip lo; ring

theorem flip_flip {s : Sp} (h : lo s s = -1) (n p : Sp) : lo (flip s n) (flip s p) = lo n p := by
  have e : lo (flip s n) (flip s p) = lo n p + 4*lo n s*lo p s + 4*lo n s*lo p s*lo s s := by
    unfold flip lo; ring
  rw [e,h]; ring

theorem flip_self {s : Sp} (h : lo s s = -1) (p : Sp) : lo (flip s s) p = -lo s p := by
  rw [lo_flip,h]; ring

theorem flip_fix {s n : Sp} (h : lo n s = 0) : flip s n = n := by
  unfold flip; simp [h]

@[ext] structure Tile where
  cuff : Fin 3 → Sp
  seam : Fin 3 → Sp

def Tile.turn (T : Tile) (i : Fin 3) : Tile :=
  ⟨fun c => flip (T.seam i) (T.cuff c),fun j => flip (T.seam i) (T.seam j)⟩

structure Tile.Ok (T : Tile) : Prop where
  cuff : ∀ c, lo (T.cuff c) (T.cuff c) = -1
  seam : ∀ i, lo (T.seam i) (T.seam i) = -1
  square : ∀ c i, c.val+i.val ≠ 2 → lo (T.cuff c) (T.seam i) = 0
  high : ∀ c i, c.val+i.val = 2 → 2.7 ≤ lo (T.cuff c) (T.seam i)
  wide : ∀ i j, i ≠ j → 3.62 ≤ lo (T.seam i) (T.seam j)

theorem Tile.Ok.turn {T : Tile} (h : T.Ok) (i : Fin 3) : (T.turn i).Ok := by
  constructor <;> intros <;> simp only [Tile.turn,flip_flip (h.seam i)]
  · exact h.cuff _
  · exact h.seam _
  · exact h.square _ _ ‹_›
  · exact h.high _ _ ‹_›
  · exact h.wide _ _ ‹_›

/-- The open tile with its open seams. -/
def Tile.In (T : Tile) (p : Sp) : Prop :=
  (∀ c, 0 < lo (T.cuff c) p) ∧ ∀ i, 0 ≤ lo (T.seam i) p

def Tile.Enter (T : Tile) (x w : Sp) (τ : ℝ) : Prop := ∀ᶠ t in 𝓝[>] τ, T.In (go x w t)

theorem cont (n x w : Sp) : Continuous (fun t => lo n (go x w t)) := by
  simp only [lo_go]
  exact (continuous_cosh.mul continuous_const).add (continuous_sinh.mul continuous_const)

variable {x w n : Sp}

/-- A zero followed by one negative value is a strict change of side. -/
theorem crosses {τ u : ℝ} (z : lo n (go x w τ) = 0) (h : τ < u)
    (neg : lo n (go x w u) < 0) :
    (∀ t, τ < t → lo n (go x w t) < 0) ∧ ∀ t, t < τ → 0 < lo n (go x w t) := by
  have e (t : ℝ) : sinh (u-τ)*lo n (go x w t) = sinh (t-τ)*lo n (go x w u) := by
    have := three n x w τ t u
    rw [z,mul_zero,zero_add] at this
    exact this
  have pos : 0 < sinh (u-τ) := sinh_pos_iff.mpr (sub_pos.mpr h)
  constructor
  · intro t ht
    have b : sinh (t-τ)*lo n (go x w u) < 0 :=
      mul_neg_of_pos_of_neg (sinh_pos_iff.mpr (sub_pos.mpr ht)) neg
    rw [←e] at b
    exact (pos_iff_neg_of_mul_neg b).mp pos
  · intro t ht
    have b : 0 < sinh (t-τ)*lo n (go x w u) :=
      mul_pos_of_neg_of_neg (sinh_neg_iff.mpr (sub_neg.mpr ht)) neg
    rw [←e] at b
    exact (pos_iff_pos_of_mul_pos b).mp pos

/-- How a geodesic leaves a tile: at a cuff, or through one seam into
the reflected tile. -/
theorem leave {T : Tile} (ok : T.Ok) (tr : Track x w) {τ e : ℝ} (lt : τ < e)
    (start : T.Enter x w τ) (out : ¬ T.In (go x w e)) :
    ∃ t, τ < t ∧ t ≤ e ∧ ((∃ c, lo (T.cuff c) (go x w t) = 0) ∨
      t < e ∧ ∃ i, lo (T.seam i) (go x w t) = 0 ∧ (∀ u, u < t → 0 < lo (T.seam i) (go x w u)) ∧
        (T.turn i).Enter x w t) := by
  let A : Set ℝ := {t | τ < t ∧ t ≤ e ∧ ∀ u, τ < u → u < t → T.In (go x w u)}
  obtain ⟨b,hb,start⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.mp start)
  have hb : τ < b := hb
  have mem : min b e ∈ A := ⟨lt_min hb lt,min_le_right _ _,fun u h k =>
    start ⟨h,k.trans_le (min_le_left _ _)⟩⟩
  have bdd : BddAbove A := ⟨e,fun t ht => ht.2.1⟩
  let t := sSup A
  have lower : τ < t := mem.1.trans_le (le_csSup bdd mem)
  have upper : t ≤ e := csSup_le ⟨_,mem⟩ (fun _ h => h.2.1)
  have inside (u : ℝ) (h : τ < u) (k : u < t) : T.In (go x w u) := by
    obtain ⟨v,hv,uv⟩ := exists_lt_of_lt_csSup ⟨_,mem⟩ k
    exact hv.2.2 u h uv
  have near : ∀ᶠ u in 𝓝[<] t, T.In (go x w u) := by
    filter_upwards [Ioo_mem_nhdsLT lower] with u hu
    exact inside u hu.1 hu.2
  have limit (n : Sp) (h : ∀ᶠ u in 𝓝[<] t, 0 ≤ lo n (go x w u)) : 0 ≤ lo n (go x w t) :=
    ge_of_tendsto ((cont n x w).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h
  have cuffs (c) : 0 ≤ lo (T.cuff c) (go x w t) := limit _ (near.mono fun _ h => (h.1 c).le)
  have seams (i) : 0 ≤ lo (T.seam i) (go x w t) := limit _ (near.mono fun _ h => h.2 i)
  refine ⟨t,lower,upper,?_⟩
  by_cases hit : ∃ c, lo (T.cuff c) (go x w t) = 0
  · exact Or.inl hit
  right
  push_neg at hit
  have pos (c) : 0 < lo (T.cuff c) (go x w t) := (cuffs c).lt_of_ne' (hit c)
  have te : t < e := upper.lt_of_ne (fun h => out (h ▸ ⟨pos,seams⟩))
  refine ⟨te,?_⟩
  have later (n : Sp) (h : 0 < lo n (go x w t)) : ∀ᶠ u in 𝓝[>] t, 0 < lo n (go x w u) :=
    ((cont n x w).continuousAt.eventually (lt_mem_nhds h)).filter_mono nhdsWithin_le_nhds
  have bad : ∃ i, ∃ u, t < u ∧ lo (T.seam i) (go x w t) = 0 ∧ lo (T.seam i) (go x w u) < 0 := by
    by_contra! no
    have sides (i) : ∀ᶠ u in 𝓝[>] t, 0 ≤ lo (T.seam i) (go x w u) := by
      rcases (seams i).eq_or_lt with z|z
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact no i u hu z.symm
      · exact (later _ z).mono fun _ h => h.le
    have all : ∀ᶠ u in 𝓝[>] t, T.In (go x w u) :=
      (eventually_all.mpr fun c => later _ (pos c)).and (eventually_all.mpr sides)
    obtain ⟨d,hd,sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp all
    have hd : t < d := hd
    have more : min d e ∈ A := by
      refine ⟨lower.trans (lt_min hd te),min_le_right _ _,fun u h k => ?_⟩
      rcases lt_trichotomy u t with r|r|r
      · exact inside u h r
      · rw [r]; exact ⟨pos,seams⟩
      · exact sub ⟨r,k.trans_le (min_le_left _ _)⟩
    exact (lt_min hd te).not_le (le_csSup bdd more)
  obtain ⟨i,u,tu,z,neg⟩ := bad
  have cr := crosses z tu neg
  refine ⟨i,z,cr.2,?_⟩
  have same (n : Sp) (h : 0 < lo n (go x w t)) :
      ∀ᶠ u in 𝓝[>] t, 0 < lo (flip (T.seam i) n) (go x w u) :=
    later _ (by rw [lo_flip,z,mul_zero,add_zero]; exact h)
  refine (eventually_all.mpr fun c => same _ (pos c)).and (eventually_all.mpr fun j => ?_)
  by_cases ij : j = i
  · subst j
    filter_upwards [self_mem_nhdsWithin] with u hu
    change 0 ≤ lo (flip (T.seam i) (T.seam i)) _
    rw [flip_self (ok.seam i)]
    exact (neg_pos.mpr (cr.1 u hu)).le
  · refine (same _ ((seams j).lt_of_ne fun h => ?_)).mono fun _ h => h.le
    have g := tr.gap (ok.seam j) (ok.seam i) h.symm z
    rw [sub_self,cosh_zero] at g
    linarith only [g,ok.wide j i ij,le_abs_self (lo (T.seam j) (T.seam i))]

#print axioms leave
end
end Klein.Hex
