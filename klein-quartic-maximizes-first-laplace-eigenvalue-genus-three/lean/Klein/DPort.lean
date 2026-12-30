import DAnchor

/-! # Covering the inward half-ball along a cuff

At an interior point of a half-cuff exactly one sheet is needed.
At a vertex the two sheets contribute opposite quadrants. The sign of
the horizontal coordinate chooses the sheet, with a tie along the seam.
-/
namespace Klein.Hexagonal
open Real UnitVector Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000

def allows (a s : ℝ) (b c : Bool) : Prop := c = b ∨ s = 0 ∨ s = a

def orientX (c : Bool) : UnitVector ≃ᵢ UnitVector :=
  if c then IsometryEquiv.refl _ else flipX

theorem orientX_x (c : Bool) (q : UnitVector) : signed c (orientX c q).x = q.x := by
  cases c
  · change - -q.x = q.x
    exact neg_neg _
  · rfl

theorem orientX_y (c : Bool) (q : UnitVector) : (orientX c q).y = q.y := by cases c <;> rfl

theorem orientX_axis (c : Bool) (u : ℝ) : orientX c (east u base) = east (signed c u) base := by
  cases c
  · change reflectAxis (east u base) = east (-u) base
    apply equal_xy <;> simp [reflectAxis,east,base]
  · rfl

abbrev portA (p : Marking) (P : Port) := width p (edgeAt P.1 0)
abbrev portB (p : Marking) (P : Port) := width p (edgeAt P.1 1)
abbrev portC (p : Marking) (P : Port) := width p (edgeAt P.1 2)

theorem port_length (p : Marking) (P : Port) :
    ![portA p P, portB p P, portC p P] P.2 = width p (edgeAt P.1 P.2) := by
  rcases P with ⟨v,j⟩
  fin_cases j <;> rfl

def localFrame (p : Marking) (P : Port) (s : ℝ) (c : Bool) : UnitVector ≃ᵢ UnitVector :=
  (centerFrame (portA p P) (portB p P) (portC p P) P.2 s).trans (orientX c)

theorem local_rim (p : Marking) (P : Port) (s : ℝ) (c : Bool) (t : ℝ)
    (ht : t ∈ Icc 0 (width p (edgeAt P.1 P.2))) :
    localFrame p P s c (develop (corners (width p) P.1) (rim P.2 (width p (edgeAt P.1 P.2)) t)) =
      east (signed c (t-s)) base := by
  rw [← port_length p P] at ht ⊢
  change orientX c (centerFrame (portA p P) (portB p P) (portC p P) P.2 s
    (develop (tile (portA p P) (portB p P) (portC p P)) _)) = _
  rw [centerFrame_rim (width_pos p _) (width_pos p _) (width_pos p _) P.2 s t ht,
    orientX_axis]

theorem local_anchor (p : Marking) (P : Port) (s : ℝ)
    (hs : s ∈ Icc 0 (width p (edgeAt P.1 P.2))) (c : Bool) :
    localFrame p P s c (develop (corners (width p) P.1) (rim P.2 (width p (edgeAt P.1 P.2)) s)) =
      base := by
  rw [local_rim p P s c s hs,sub_self]
  cases c <;> simp [signed,zero_axis]

theorem local_flip (p : Marking) (P : Port) (s : ℝ) (c : Bool) (x : Hull) :
    localFrame p P s (!c) (develop (corners (width p) P.1) x) =
      reflectAxis (localFrame p P s c (develop (corners (width p) P.1) x)) := by
  cases c
  · let q := centerFrame (portA p P) (portB p P) (portC p P) P.2 s
      (develop (corners (width p) P.1) x)
    change q = reflectAxis (reflectAxis q)
    apply equal_xy <;> simp [reflectAxis]
  · rfl

theorem local_y_eq (p : Marking) (P : Port) (s : ℝ) (c : Bool) (q : UnitVector) :
    (localFrame p P s c q).y =
      support (portA p P) (portB p P) (portC p P) (2 * (P.2.val : Fin 6)) q :=
  (orientX_y c _).trans (centerFrame_y _ _ _ _ _ _)

theorem local_y (p : Marking) (P : Port) (s : ℝ) (c : Bool) (x : Hull) :
    0 ≤ (localFrame p P s c (develop (corners (width p) P.1) x)).y := by
  rw [local_y_eq]
  exact support_develop_nonneg (width_pos p _) (width_pos p _) (width_pos p _) _ _

theorem local_y_zero (p : Marking) (P : Port) (s : ℝ) (c : Bool) (x : Hull) :
    (localFrame p P s c (develop (corners (width p) P.1) x)).y = 0 ↔
      ∃ t ∈ Icc 0 (width p (edgeAt P.1 P.2)), rim P.2 (width p (edgeAt P.1 P.2)) t = x := by
  rw [local_y_eq]
  refine (support_develop_zero (width_pos p _) (width_pos p _) (width_pos p _) _ _).trans ?_
  refine ⟨fun h => LiesOn.rim (j:=P.2) h (width_pos p _), ?_⟩
  rintro ⟨t,_,rfl⟩
  exact rim_liesOn _ _ _

theorem local_first (p : Marking) (P : Port) (c : Bool) (q : UnitVector) :
    signed c (localFrame p P 0 c q).x =
    support (portA p P) (portB p P) (portC p P) (2 * (P.2.val : Fin 6) - 1) q :=
  (orientX_x c _).trans (centerFrame_first (width_pos p _) (width_pos p _) (width_pos p _) _ _)

theorem local_last (p : Marking) (P : Port) (c : Bool) (q : UnitVector) :
    -signed c (localFrame p P (width p (edgeAt P.1 P.2)) c q).x =
    support (portA p P) (portB p P) (portC p P) (2 * (P.2.val : Fin 6) + 1) q := by
  rw [← port_length p P]
  exact (congrArg Neg.neg (orientX_x c _)).trans (centerFrame_last _ _ _ _ _)

theorem local_tie (p : Marking) (P : Port) (s : ℝ) (c : Bool) (x : Hull) :
    let q := localFrame p P s c (develop (corners (width p) P.1) x)
    (s = 0 → 0 ≤ signed c q.x ∧ (q.x = 0 ↔ LiesOn (2 * (P.2.val : Fin 6) - 1) x)) ∧
    (s = width p (edgeAt P.1 P.2) → signed c q.x ≤ 0 ∧
      (q.x = 0 ↔ LiesOn (2 * (P.2.val : Fin 6) + 1) x)) := by
  have h (z : ℝ) : z = 0 ↔ signed c z = 0 := by cases c <;> simp [signed]
  dsimp only
  constructor
  · intro e
    subst s
    rw [h,local_first]
    exact ⟨support_develop_nonneg (width_pos p _) (width_pos p _) (width_pos p _) _ _,
      support_develop_zero (width_pos p _) (width_pos p _) (width_pos p _) _ _⟩
  · intro e
    subst s
    rw [h,← neg_nonneg,← neg_eq_zero,local_last]
    exact ⟨support_develop_nonneg (width_pos p _) (width_pos p _) (width_pos p _) _ _,
      support_develop_zero (width_pos p _) (width_pos p _) (width_pos p _) _ _⟩

theorem port_incident (p : Marking) (P : Port) (s : ℝ)
    (hs : s ∈ Icc 0 (width p (edgeAt P.1 P.2))) (k : Fin 6)
    (hk : LiesOn k (rim P.2 (width p (edgeAt P.1 P.2)) s)) :
    k = 2 * (P.2.val : Fin 6) ∨
    (k = 2 * (P.2.val : Fin 6) - 1 ∧ s = 0) ∨
    (k = 2 * (P.2.val : Fin 6) + 1 ∧ s = width p (edgeAt P.1 P.2)) := by
  rw [← port_length p P] at hs hk ⊢
  rcases incident_cases (rim_liesOn P.2 _ _) hk with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨rfl,(cuff_anchor_start (width_pos p _) (width_pos p _)
      (width_pos p _) _ s hs).mp hk⟩)
  · exact Or.inr (Or.inr ⟨rfl,(cuff_anchor_finish (width_pos p _) (width_pos p _)
      (width_pos p _) _ s hs).mp hk⟩)

theorem choose_sheet (a s : ℝ) (ha : 0 < a) (b : Bool) (u : ℝ) :
    ∃ c, allows a s b c ∧ (s = 0 → 0 ≤ signed c u) ∧ (s = a → signed c u ≤ 0) := by
  by_cases h : s = 0
  · subst s
    rcases le_total 0 u with e|e
    · exact ⟨true,.inr (.inl rfl),fun _ => e,fun he => (ha.ne he).elim⟩
    · exact ⟨false,.inr (.inl rfl),fun _ => neg_nonneg.mpr e,fun he => (ha.ne he).elim⟩
  by_cases h' : s = a
  · rcases le_total 0 u with e|e
    · exact ⟨false,.inr (.inr h'),fun he => (h he).elim,fun _ => neg_nonpos.mpr e⟩
    · exact ⟨true,.inr (.inr h'),fun he => (h he).elim,fun _ => e⟩
  exact ⟨b,.inl rfl,fun he => (h he).elim,fun he => (h' he).elim⟩

theorem local_fill (p : Marking) (P : Port) (s : ℝ)
    (hs : s ∈ Icc 0 (width p (edgeAt P.1 P.2))) (b : Bool) :
    ∃ R > 0, ∀ q ∈ Metric.ball UnitVector.base R, 0 ≤ q.y →
      ∃ (c : Bool) (x : Hull), allows (width p (edgeAt P.1 P.2)) s b c ∧
        localFrame p P s c (develop (corners (width p) P.1) x) = q := by
  let u := rim P.2 (width p (edgeAt P.1 P.2)) s
  have ha : 0 < portA p P := width_pos p _
  have hb : 0 < portB p P := width_pos p _
  have hc : 0 < portC p P := width_pos p _
  obtain ⟨R,hR,h⟩ := tile_sector ha hb hc u
  refine ⟨R,hR,?_⟩
  intro q hq hy
  obtain ⟨c,hc',hl,hr⟩ := choose_sheet _ s (width_pos p (edgeAt P.1 P.2)) b q.x
  let y := (localFrame p P s c).symm q
  have fy : localFrame p P s c y = q := (localFrame p P s c).apply_symm_apply q
  have near : y ∈ Metric.ball (develop (corners (width p) P.1) u) R := by
    rw [Metric.mem_ball,← (localFrame p P s c).dist_eq,fy,local_anchor p P s hs c]
    exact hq
  have hy' : y ∈ Set.range (develop (corners (width p) P.1)) := by
    apply (h y near).mpr
    intro k hk
    rcases port_incident p P s hs k hk with rfl | ⟨rfl,h0⟩ | ⟨rfl,he⟩
    · rw [← local_y_eq p P s c y,fy]
      exact hy
    · rw [h0] at fy
      rw [← local_first p P c y,fy]
      exact hl h0
    · rw [← local_last p P c y,← he,fy]
      exact neg_nonneg.mpr (hr he)
  obtain ⟨x,hx⟩ := hy'
  exact ⟨c,x,hc',by rw [hx,fy]⟩

#print axioms local_fill
#print axioms local_tie
end
end Klein.Hexagonal
