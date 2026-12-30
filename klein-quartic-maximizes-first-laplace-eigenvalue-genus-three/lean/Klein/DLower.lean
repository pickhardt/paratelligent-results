import DStar
import DPortJump
import DGate

/-! The signed coordinate on the central axis survives every nearby
free crossing. Clearance is required only on the two incident ports. -/
namespace Klein.Hexagonal
open Set Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

open UnitVector
namespace CuffStar
variable {p : Marking} {i : Fin 6} (C : CuffStar p i)

def safe (e : Bool) (R : ℝ) : Prop :=
  (∀ c x, dist (C.coord e c x) base < R →
    (∀ k a t, x = rim k a t → k = (terminal i e).2) ∧
    (∀ j t, x = seamPoint j t → (C.s e = 0 ∨ C.s e = width p i) ∧
      ∀ d, C.coord e c x = C.coord e d x)) ∧
  ∀ c d s t, C.ok e c → |s - C.s e| < R →
    matchAt (width p i) (shift p i) c d s t →
    C.ok (!e) d ∧ signed c (s-C.s e) + signed d (t-C.s (!e)) = 0

theorem safe_small (e : Bool) (A B : ℝ) (le : A ≤ B) (k : C.safe e B) : C.safe e A :=
  ⟨fun c x h => k.1 c x (h.trans_le le),fun c d s t hc h => k.2 c d s t hc (h.trans_le le)⟩

theorem safe_radius : ∃ R > 0, ∀ e, C.safe e R := by
  apply uniform_finite C.safe_small
  intro e
  obtain ⟨A,hA,f⟩ := port_avoid p (terminal i e) (C.s e) (C.slot e)
  rw [terminal_edge] at f
  obtain ⟨B,hB,g⟩ := local_match (width_pos p i) (C.joins e)
  refine ⟨min A B,lt_min hA hB,?_,fun c d s t hc h =>
    g c d s t hc (h.trans_le (min_le_right _ _))⟩
  intro c x h
  rw [coord,turn_dist] at h
  have a := f c x (h.trans_le (min_le_left _ _))
  exact ⟨a.1,fun j t r => ⟨(a.2 j t r).1,
    fun d => congrArg (collarTurn e) ((a.2 j t r).2 d)⟩⟩

theorem forward {e c d : Bool} {s t R : ℝ} (k : C.safe e R) (h : C.ok e c)
    (l : dist (C.dev (bank (terminal i e) c (width p i) s)) base < R)
    (m : matchAt (width p i) (shift p i) c d s t) :
    C.live (sheet (bank (terminal i (!e)) d (width p i) t)) ∧
    C.dev (bank (terminal i e) c (width p i) s) =
      C.dev (bank (terminal i (!e)) d (width p i) t) := by
  rw [C.dev_bank e c s m.1,axis_dist,signed_abs,signed_abs] at l
  obtain ⟨hd,he⟩ := k.2 c d s t h l m
  refine ⟨⟨!e,rfl,hd⟩,?_⟩
  rw [C.dev_bank e c s m.1,C.dev_bank (!e) d t m.2.1,signed_flip]
  have sign : ∀ b : Bool, ∀ a : ℝ, signed b (-a) = -signed b a := by
    intro b a
    cases b <;> rfl
  rw [eq_neg_of_add_eq_zero_left he,sign]

theorem cross {R : ℝ} (safeR : ∀ e, C.safe e R)
    (x y : Raw) (a : C.live (sheet x)) (l : dist (C.dev x) base < R)
    (g : (net p).leg x y 0 ∨ (net p).leg y x 0) :
    C.live (sheet y) ∧ C.dev x = C.dev y := by
  obtain ⟨e,c,t,rfl,hc⟩ := C.live_cases a
  have d := l
  rw [dev_raw] at d
  obtain ⟨rim_near,seam_near⟩ := (safeR e).1 c t d
  rcases cross_of_leg g with ⟨f,h⟩|⟨j,u,e₁,e₂,e₃⟩|⟨k,b,d',f,s,u,m,he,rfl⟩
  · refine ⟨f ▸ a,?_⟩
    obtain ⟨v,b,u⟩ := y
    change ((terminal i e).1,c) = (v,b) at f
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj f
    change develop (corners (width p) (terminal i e).1) t =
      develop (corners (width p) (terminal i e).1) u at h
    change C.dev _ = C.dev (raw i e c u)
    rw [dev_raw,dev_raw,coord,coord,atPort,atPort,h]
  · obtain ⟨v,b,u'⟩ := y
    change (terminal i e).1 = v at e₂
    change t = u' at e₃
    subst v u'
    obtain ⟨edge,f⟩ := seam_near j u e₁
    refine ⟨⟨e,rfl,Or.inr edge⟩,?_⟩
    exact (C.dev_raw e c t).trans ((f b).trans (C.dev_raw e b t).symm)
  · change ((terminal i e).1,c,t) =
      ((terminal k b).1,d',rim (terminal k b).2 (width p k) s) at he
    obtain ⟨hv,hq⟩ := Prod.mk.inj he
    obtain ⟨hb,ht⟩ := Prod.mk.inj hq
    have hj := rim_near _ _ _ ht
    have hi : i = k := by rw [← terminal_edge i e,← terminal_edge k b,hv,hj]
    subst k
    have he' := terminal_inj i e b hv
    subst b d'
    change raw i e c t = bank (terminal i e) c (width p i) s at he
    rw [he] at l ⊢
    exact C.forward (safeR e) hc l m

theorem inside (v : Fin 4) (b : Bool) (x y : Hull) (h : C.live (v,b)) :
    dist (C.dev (v,b,x)) (C.dev (v,b,y)) ≤ chordCost (corners (width p) v) x y := by
  obtain ⟨e,hv,_⟩ := h
  change v = (terminal i e).1 at hv
  subst v
  change dist (C.dev (raw i e b x)) (C.dev (raw i e b y)) ≤ _
  rw [dev_raw,dev_raw,coord,coord,(collarTurn e).dist_eq,atPort,atPort,
    (localFrame _ _ _ _).dist_eq,chord_dist]

def patch {R r : ℝ} (k : ∀ e, C.safe e R) (hr : 0 < r) (le : 3*r ≤ R) : Patch p where
  active := C.live
  dev := C.dev
  base := C.anchor
  usesBase := C.anchor_live
  r := r
  pos := hr
  inside := C.inside
  jump := by
    intro x y a d g
    rw [C.anchor_dev] at d
    exact C.cross k x y a (d.trans_le le) g

#print axioms patch
end CuffStar
end
end Klein.Hexagonal
