import DNet
import DMatch
import CXRim

/-! # Transporting a center across any sufficiently near jump

For each ordered pair of sheets, the legal part of a cuff is compact
and matching preserves distance. A jump from a nearby point therefore
transports the center itself. This includes endpoint matches. The
corresponding transport across a seam preserves the entire tile view.
-/
namespace Klein.Hexagonal
open Real Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 18000

theorem view_continuous (v : Corners) : Continuous (develop v) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [Metric.continuousAt_iff]
  intro ε he
  have hc : Continuous (fun y => chordCost v y x) :=
    (cost_cont v).comp (continuous_id.prodMk continuous_const)
  obtain ⟨δ,d,h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x:=x)) ε he
  refine ⟨δ,d,?_⟩
  intro y hy
  have t := h hy
  change dist (chordCost v y x) (chordCost v x x) < ε at t
  rwa [cost_diag,Real.dist_eq,sub_zero,abs_of_nonneg (cost_ge _ _ _),chord_dist] at t

theorem seam_continuous (j : Fin 3) : Continuous (seamPoint j) := by
  let t : ℝ → ℝ := fun u => max 0 (min 1 u)
  have h : Continuous t := continuous_const.max (continuous_const.min continuous_id)
  apply Continuous.subtype_mk
  exact ((continuous_const.sub h).smul continuous_const).add (h.smul continuous_const)

theorem seam_range (j : Fin 3) : IsCompact (range (seamPoint j)) := by
  have e : range (seamPoint j) = seamPoint j '' (Icc 0 1) := by
    refine Subset.antisymm ?_ (image_subset_range _ _)
    rintro _ ⟨t,rfl⟩
    let s := max 0 (min 1 t)
    have hlo : 0 ≤ s := le_max_left _ _
    have hhi : s ≤ 1 := max_le zero_le_one (min_le_left _ _)
    refine ⟨s,⟨hlo,hhi⟩,?_⟩
    apply Subtype.ext
    simp only [seamPoint,onEdge,min_eq_right hhi,max_eq_right hlo]
    rfl
  rw [e]
  exact isCompact_Icc.image (seam_continuous j)

theorem near_compact (o : UnitVector) {S : Set UnitVector} (hs : IsCompact S) :
    ∃ R : ℝ, 0 < R ∧ ∀ u ∈ S, dist o u < R → o ∈ S := by
  by_cases ho : o ∈ S
  · exact ⟨1,zero_lt_one,fun _ _ _ => ho⟩
  obtain ⟨R,hR,k⟩ := Metric.isOpen_iff.mp hs.isClosed.isOpen_compl o ho
  refine ⟨R,hR,fun u hu h => False.elim ((k ?_) hu)⟩
  rwa [Metric.mem_ball,dist_comm]

theorem bank_dist (p : Marking) {i : Fin 6} {P : Port}
    (he : edgeAt P.1 P.2 = i) (b : Bool) {s t : ℝ}
    (hs : s ∈ Icc 0 (width p i)) (ht : t ∈ Icc 0 (width p i)) :
    dist (view p (bank P b (width p i) s)) (view p (bank P b (width p i) t)) = |s-t| := by
  subst i
  rw [← rim_cost p P.1 P.2 hs ht,chord_dist]
  rfl

theorem bank_compact (p : Marking) {i : Fin 6} {P : Port}
    (he : edgeAt P.1 P.2 = i) (b c : Bool) :
    IsCompact ((fun s => view p (bank P b (width p i) s)) ''
      {s | ∃ t, matchAt (width p i) (shift p i) b c s t}) := by
  apply (match_compact (width_pos p _) b c).image_of_continuousOn
  apply LipschitzOnWith.continuousOn (K:=1)
  apply LipschitzOnWith.of_dist_le_mul
  rintro x ⟨s,hs⟩ y ⟨t,ht⟩
  simp only [NNReal.coe_one,one_mul,Real.dist_eq,bank_dist p he b hs.1 ht.1,le_refl]

def entryPort (d : Bool) (i : Fin 6) : Port := if d then origin i else target i

theorem entry_index (d : Bool) (i : Fin 6) :
    edgeAt (entryPort d i).1 (entryPort d i).2 = i := by
  cases d
  · exact (ports i).2
  · exact (ports i).1

theorem bank_free (p : Marking) (d : Bool) (i : Fin 6) (b c : Bool) (s t : ℝ)
    (h : matchAt (width p i) (shift p i) b c s t) :
    Free p (bank (entryPort d i) b (width p i) s) (bank (entryPort (!d) i) c (width p i) t) := by
  cases d
  · exact .back (.one (.stitch _ _ _ _ _ (match_swap.mp h)))
  · exact .one (.stitch _ _ _ _ _ h)

private def CrossesFrom (p : Marking) (x y z : Raw) (R : ℝ) :=
  sheet x = sheet y → dist (view p x) (view p y) < R →
  ∃ u, Free p x u ∧ sheet u = sheet z ∧ dist (view p u) (view p z) ≤ dist (view p x) (view p y)

private theorem seam_radius (p : Marking) (x : Raw) :
    ∃ R : ℝ, 0 < R ∧ ∀ (j : Fin 3) (v : Fin 4) (b : Bool) (t : ℝ),
      CrossesFrom p x (v,b,seamPoint j t) (v,!b,seamPoint j t) R := by
  refine uniform_finite (P:=fun j R => ∀ (v : Fin 4) (b : Bool) (t : ℝ),
    CrossesFrom p x (v,b,seamPoint j t) (v,!b,seamPoint j t) R)
    (fun _ _ _ le k v b t sh lt => k v b t sh (lt.trans_le le)) ?_
  intro j
  obtain ⟨R,hR,k⟩ := near_compact (view p x)
    ((seam_range j).image (view_continuous (corners (width p) x.1)))
  refine ⟨R,hR,?_⟩
  intro v b t sh lt
  have he : x.1 = v := (Prod.mk.inj sh).1
  subst v
  obtain ⟨_,⟨a,rfl⟩,eq⟩ := k _ ⟨seamPoint j t,⟨t,rfl⟩,rfl⟩ lt
  have hz : Free p x (x.1,b,seamPoint j a) := direct_zero sh eq.symm
  refine ⟨(x.1,!b,seamPoint j a),free_trans hz (.one (.seam ..)),rfl,?_⟩
  rw [← eq]
  exact le_rfl

private abbrev Key := Bool × Fin 6 × Bool × Bool

private theorem jump_exists (p : Marking) (x : Raw) (y z : ℝ → Raw) (M : ℝ → ℝ → Prop)
    (I : ∀ s t, sheet (y s) = sheet (y t)) (J : ∀ s t, sheet (z s) = sheet (z t))
    (K : IsCompact ((fun s => view p (y s)) '' {s| ∃ t, M s t}))
    (F : ∀ s t, M s t → Free p (y s) (z t))
    (G : ∀ s t u v, M s t → M u v →
      dist (view p (z v)) (view p (z t)) = dist (view p (y u)) (view p (y s))) :
    ∃ R : ℝ, 0 < R ∧ ∀ s t, M s t → CrossesFrom p x (y s) (z t) R := by
  obtain ⟨R,hR,k⟩ := near_compact (view p x) K
  refine ⟨R,hR,?_⟩
  intro s t st sh lt
  obtain ⟨u,⟨v,uv⟩,eq⟩ := k (view p (y s)) ⟨s,⟨t,st⟩,rfl⟩ lt
  have hz := direct_zero (p:=p) (sh.trans (I s u)) eq.symm
  refine ⟨z v,free_trans hz (F u v uv),J v t,?_⟩
  change view p (y u) = view p x at eq
  rw [G s t u v st uv,eq]

private theorem bank_parameter (p : Marking) (d : Bool) (i : Fin 6) (b c : Bool)
    (s t u v : ℝ) (st : matchAt (width p i) (shift p i) b c s t)
    (uv : matchAt (width p i) (shift p i) b c u v) :
    dist (view p (bank (entryPort (!d) i) c (width p i) v))
        (view p (bank (entryPort (!d) i) c (width p i) t)) =
      dist (view p (bank (entryPort d i) b (width p i) u))
        (view p (bank (entryPort d i) b (width p i) s)) := by
  have a := bank_dist p (entry_index (!d) i) c (s:=v) (t:=t) uv.2.1 st.2.1
  have b' := bank_dist p (entry_index d i) b (s:=u) (t:=s) uv.1 st.1
  have c' := match_same (width_pos p i) uv st
  exact a.trans (c'.symm.trans b'.symm)

private def bank_jump (p : Marking) (x : Raw) (d : Bool) (i : Fin 6) (b c : Bool) (R : ℝ) :=
  ∀ s t, matchAt (width p i) (shift p i) b c s t →
    CrossesFrom p x (bank (entryPort d i) b (width p i) s)
      (bank (entryPort (!d) i) c (width p i) t) R

theorem sheet_bank (P : Port) (b : Bool) (a s t : ℝ) :
    sheet (bank P b a s) = sheet (bank P b a t) := by
  simp only [sheet,bank]
private theorem jump_bank (p : Marking) (x : Raw) (d : Bool) (i : Fin 6) (b c : Bool) :
    ∃ R : ℝ, 0 < R ∧ bank_jump p x d i b c R := by
  unfold bank_jump
  exact jump_exists p x (bank (entryPort d i) b (width p i))
    (bank (entryPort (!d) i) c (width p i)) (matchAt (width p i) (shift p i) b c)
    (sheet_bank _ _ _) (sheet_bank _ _ _) (bank_compact p (entry_index d i) b c)
    (bank_free p d i b c) (bank_parameter p d i b c)

private theorem bank_radius (p : Marking) (x : Raw) :
    ∃ R : ℝ, 0 < R ∧ ∀ k : Key, bank_jump p x k.1 k.2.1 k.2.2.1 k.2.2.2 R := by
  exact uniform_finite (P:=fun k : Key => bank_jump p x k.1 k.2.1 k.2.2.1 k.2.2.2)
    (fun _ _ _ le h s t st sh lt => h s t st sh (lt.trans_le le))
    (fun k => jump_bank p x k.1 k.2.1 k.2.2.1 k.2.2.2)
theorem lift_radius (p : Marking) (x : Raw) :
    ∃ R : ℝ, 0 < R ∧ ∀ y z : Raw, sheet x = sheet y → dist (view p x) (view p y) < R →
      ((net p).leg y z 0 ∨ (net p).leg z y 0) →
      ∃ u, Free p x u ∧ sheet u = sheet z ∧
        dist (view p u) (view p z) ≤ dist (view p x) (view p y) := by
  obtain ⟨A,hA,ha⟩ := seam_radius p x
  obtain ⟨B,hB,hb⟩ := bank_radius p x
  have inside {y z : Raw} (h : sheet y = sheet z)
      (k : dist (view p y) (view p z) = 0) :
      CrossesFrom p x y z (min A B) := by
    intro sh _
    refine ⟨x,.stay _,sh.trans h,?_⟩
    rw [dist_eq_zero.mp k]
  have both {y z : Raw} {r : ℝ} (h : (net p).leg y z r) (e : r = 0) :
      CrossesFrom p x y z (min A B) ∧ CrossesFrom p x z y (min A B) := by
    change Leg (width p) (shift p) _ _ _ at h
    cases h with
    | inside v b y z =>
      rw [chord_dist] at e
      exact ⟨inside rfl e,inside rfl ((dist_comm _ _).trans e)⟩
    | seam v b j t =>
      constructor
      · exact fun sh lt => ha j v b t sh (lt_of_lt_of_le lt (min_le_left _ _))
      · have h := ha j v (!b) t
        rw [Bool.not_not] at h
        exact fun sh lt => h sh (lt_of_lt_of_le lt (min_le_left _ _))
    | stitch i b c s t h =>
      constructor
      · exact fun sh lt => hb (true,i,b,c) s t h sh (lt_of_lt_of_le lt (min_le_right _ _))
      · exact fun sh lt => hb (false,i,c,b) t s (match_swap.mp h) sh
          (lt_of_lt_of_le lt (min_le_right _ _))
  refine ⟨min A B,lt_min hA hB,?_⟩
  rintro y z sh lt (h|h)
  · exact (both h rfl).1 sh lt
  · exact (both h rfl).2 sh lt

#print axioms lift_radius
end
end Klein.Hexagonal
