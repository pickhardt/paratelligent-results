import DNet

/-! A metric ball in the quotient from a local development on raw tiles. -/
namespace Klein.Hexagonal
open Set Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 14000

variable {Y : Type} [MetricSpace Y]

def HyperbolicAt (y : Y) : Prop :=
  ∃ (o : UnitVector) (r : ℝ) (_ : 0 < r)
    (e : ↥(Metric.ball y r) ≃ᵢ ↥(Metric.ball o r)),
    ∀ h : y ∈ Metric.ball y r, (e ⟨y,h⟩).val = o

/-- Give both balls all their representatives, then identify them by
equality of the distance matrices. No choice of representatives must be
continuous in the simplex coordinates. -/
theorem ball_equiv {X : Type} {a : X → Y} {d : X → UnitVector}
    {u : X} {R : ℝ} (hr : 0 < R) (S : X → Prop) (hu : S u)
    (left : ∀ y ∈ Metric.ball (a u) R, ∃ v, S v ∧ a v = y)
    (right : ∀ p ∈ Metric.ball (d u) R, ∃ v, S v ∧ d v = p)
    (eq : ∀ v w, S v → S w → dist (a v) (a w) = dist (d v) (d w)) :
    HyperbolicAt (a u) := by
  choose f hf ef using left
  let g : ↥(Metric.ball (a u) R) → ↥(Metric.ball (d u) R) :=
    fun y => ⟨d (f y.val y.property),by
      rw [Metric.mem_ball,← eq _ _ (hf _ _) hu,ef]
      exact y.property⟩
  have iso : Isometry g := by
    apply Isometry.of_dist_eq
    intro y z
    change dist (d (f y.val y.property)) (d (f z.val z.property)) = dist y.val z.val
    rw [← eq _ _ (hf _ _) (hf _ _),ef,ef]
  have cancel (y : ↥(Metric.ball (a u) R)) (v) (hv : S v) (e : a v = y.val) :
      (g y).val = d v := by
    apply dist_eq_zero.mp
    change dist (d (f y.val y.property)) (d v) = 0
    rw [← eq _ _ (hf _ _) hv,ef,e,dist_self]
  have onto : Function.Surjective g := by
    rintro ⟨p,hp⟩
    obtain ⟨v,hv,rfl⟩ := right p hp
    have h : a v ∈ Metric.ball (a u) R := by
      rw [Metric.mem_ball,eq _ _ hv hu]
      exact hp
    exact ⟨⟨a v,h⟩,Subtype.ext (cancel _ _ hv rfl)⟩
  exact ⟨d u,R,hr,⟨Equiv.ofBijective g ⟨iso.injective,onto⟩,iso⟩,
    fun h => cancel ⟨a u,h⟩ u hu rfl⟩

structure Patch (p : Marking) where
  active : Sheet → Prop
  dev : Raw → UnitVector
  base : Raw
  usesBase : active (sheet base)
  r : ℝ
  pos : 0 < r
  inside : ∀ v b x y, active (v,b) →
    dist (dev (v,b,x)) (dev (v,b,y)) ≤ chordCost (corners (width p) v) x y
  jump : ∀ x y, active (sheet x) → dist (dev x) (dev base) < 3*r →
    ((net p).leg x y 0 ∨ (net p).leg y x 0) → active (sheet y) ∧ dev x = dev y

namespace Patch
variable {p : Marking} (P : Patch p)

def near (x : Raw) := P.active (sheet x) ∧ dist (P.dev x) (P.dev P.base) < P.r

theorem here : P.near P.base :=
  ⟨P.usesBase,by rw [dist_self]; exact P.pos⟩

def probeAt (w x : Raw) : ℝ := by
  classical
  exact if P.active (sheet x) then min (2*P.r) (dist (P.dev x) (P.dev w)) else 2*P.r

theorem value {w x : Raw} (h : P.active (sheet x)) :
    P.probeAt w x = min (2*P.r) (dist (P.dev x) (P.dev w)) := by
  simp [probeAt,h]

theorem step {w x y : Raw} (k : P.near w)
    {a : ℝ} (h : (net p).leg x y a ∨ (net p).leg y x a) :
    P.probeAt w y ≤ P.probeAt w x + a := by
  have ha : 0 ≤ a := h.elim (net p).nonneg (net p).nonneg
  have cap : P.probeAt w y ≤ 2*P.r := by
    unfold probeAt
    split
    · exact min_le_left _ _
    · exact le_rfl
  by_cases lt : P.probeAt w x < 2*P.r
  case neg => exact cap.trans ((le_of_not_gt lt).trans (le_add_of_nonneg_right ha))
  have active : P.active (sheet x) := by
    by_contra no
    simp [probeAt,no] at lt
  rw [P.value active] at lt ⊢
  have short := (min_lt_iff.mp lt).resolve_left (lt_irrefl _)
  rw [min_eq_right short.le]
  by_cases zero : a = 0
  · subst a
    have d : dist (P.dev x) (P.dev P.base) < 3*P.r := by
      linarith only [short,k.2,dist_triangle (P.dev x) (P.dev w) (P.dev P.base)]
    obtain ⟨ay,e⟩ := P.jump x y active d h
    rw [P.value ay,e,add_zero]
    exact min_le_right _ _
  have paid {u v : Raw} (l : (net p).leg u v a) :
      sheet u = sheet v ∧ (P.active (sheet u) → dist (P.dev u) (P.dev v) ≤ a) := by
    change Leg (width p) (shift p) _ _ _ at l
    cases l with
    | inside => exact ⟨rfl,P.inside _ _ _ _⟩
    | seam | stitch => exact (zero rfl).elim
  have f : P.active (sheet y) ∧ dist (P.dev y) (P.dev x) ≤ a := by
    rcases h with t|t
    · exact ⟨(paid t).1 ▸ active,(dist_comm _ _).le.trans ((paid t).2 active)⟩
    · have ay : P.active (sheet y) := (paid t).1.symm ▸ active
      exact ⟨ay,(paid t).2 ay⟩
  rw [P.value f.1,add_comm]
  exact (min_le_right _ _).trans ((dist_triangle _ _ _).trans (add_le_add_right f.2 _))

theorem lower {w : Raw} (kw : P.near w) (x : Raw) :
    P.probeAt w x ≤ (net p).gap w x := by
  have h := Chain.bound (N:=net p) (F:=P.probeAt w)
    (fun l => ⟨P.step kw (.inl l),P.step kw (.inr l)⟩) w x
  rw [P.value kw.1,dist_self,min_eq_right (by linarith only [P.pos]),sub_zero] at h
  exact h

theorem small {x : Raw} (h : (net p).gap P.base x < P.r) : P.near x := by
  have q := lt_of_le_of_lt (P.lower P.here x) h
  have big : ¬ 2*P.r < P.r := by linarith only [P.pos]
  unfold probeAt at q
  split at q
  · rename_i a
    exact ⟨a,(min_lt_iff.mp q).resolve_left big⟩
  · exact (big q).elim

theorem no_shortcut {x y : Raw} (hx : P.near x) (hy : P.near y) :
    dist (P.dev x) (P.dev y) ≤ (net p).gap x y := by
  have h := P.lower hx y
  rw [P.value hy.1,dist_comm (P.dev y) (P.dev x)] at h
  have le : dist (P.dev x) (P.dev y) ≤ 2*P.r := by
    linarith only [hx.2,hy.2,dist_triangle_right (P.dev x) (P.dev y) (P.dev P.base)]
  rwa [min_eq_right le] at h

theorem chart
    (fill : ∀ q ∈ Metric.ball (P.dev P.base) P.r, ∃ x, P.active (sheet x) ∧ P.dev x = q)
    (upper : ∀ x y, P.near x → P.near y → (net p).gap x y ≤ dist (P.dev x) (P.dev y)) :
    HyperbolicAt ((net p).point P.base) := by
  refine ball_equiv (a:=(net p).point) (d:=P.dev) P.pos P.near P.here ?_ ?_
    (fun x y hx hy => le_antisymm (upper x y hx hy) (P.no_shortcut hx hy))
  · intro z
    refine Quotient.inductionOn z ?_
    intro x h
    rw [Metric.mem_ball,dist_comm] at h
    exact ⟨x,P.small h,rfl⟩
  · intro q hq
    obtain ⟨x,hx,rfl⟩ := fill q hq
    exact ⟨x,⟨hx,hq⟩,rfl⟩

#print axioms chart
end Patch
end
end Klein.Hexagonal
