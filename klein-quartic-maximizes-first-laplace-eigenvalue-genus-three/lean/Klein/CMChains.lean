import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Linarith

/-! A chain may cross arbitrarily many tiles. Separation takes place
only after the infimum is formed. -/
namespace Klein.Hexagonal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2400000
variable {X : Type}

inductive Chain (leg : X → X → ℝ → Prop) : X → X → ℝ → Prop
  | stay (x : X) : Chain leg x x 0
  | one {x y a} : leg x y a → Chain leg x y a
  | back {x y a} : Chain leg x y a → Chain leg y x a
  | join {x y z a b} : Chain leg x y a → Chain leg y z b → Chain leg x z (a + b)

structure Net (X : Type) where
  leg : X → X → ℝ → Prop
  nonneg : ∀ {x y r}, leg x y r → 0 ≤ r
  connected : ∀ x y, ∃ r, Chain leg x y r

namespace Net
variable (N : Net X)
def costs (x y : X) := {r | Chain N.leg x y r}
def gap (x y : X) := sInf (N.costs x y)

theorem bounded (x y : X) : 0 ∈ lowerBounds (N.costs x y) := by
  intro r h
  change Chain N.leg x y r at h
  induction h with
  | stay => exact le_rfl
  | one q => exact N.nonneg q
  | back _ h => exact h
  | join _ _ h k => exact add_nonneg h k

theorem ge (x y : X) : 0 ≤ N.gap x y :=
  le_csInf (N.connected x y : (N.costs x y).Nonempty) (fun _ h => N.bounded x y h)

theorem le {x y : X} {r : ℝ} (h : Chain N.leg x y r) : N.gap x y ≤ r :=
  csInf_le ⟨0,N.bounded x y⟩ h

theorem diag (x : X) : N.gap x x = 0 := le_antisymm (N.le (.stay _)) (N.ge x x)

theorem comm (x y : X) : N.gap x y = N.gap y x := by
  have h : N.costs x y = N.costs y x :=
    Set.ext fun _ => ⟨Chain.back,Chain.back⟩
  exact congrArg sInf h

theorem tri (x y z : X) : N.gap x z ≤ N.gap x y + N.gap y z := by
  apply sub_le_iff_le_add.mp
  refine le_csInf (N.connected x y : (N.costs x y).Nonempty) ?_
  intro a ha
  rw [sub_le_iff_le_add,add_comm]
  apply sub_le_iff_le_add.mp
  refine le_csInf (N.connected y z : (N.costs y z).Nonempty) ?_
  intro b hb
  rw [sub_le_iff_le_add,add_comm]
  exact N.le (.join ha hb)

def zero : Setoid X where
  r x y := N.gap x y = 0
  iseqv := ⟨N.diag,fun {x y} h => (N.comm y x).trans h,by
    intro x y z h k
    change N.gap x y = 0 at h
    change N.gap y z = 0 at k
    exact le_antisymm (by linarith only [N.tri x y z,h,k]) (N.ge _ _)⟩

theorem congr_gap (x y u v : X) (h : N.zero x u) (k : N.zero y v) :
    N.gap x y = N.gap u v := by
  change N.gap x u = 0 at h
  change N.gap y v = 0 at k
  linarith only [h,k,N.comm x u,N.comm y v,N.tri x u y,N.tri u v y,N.tri u x v,N.tri x y v]

def Space := Quotient N.zero
def point (x : X) : N.Space := Quotient.mk N.zero x

instance metric : MetricSpace N.Space where
  dist p q := Quotient.liftOn₂ p q N.gap N.congr_gap
  dist_self p := Quotient.inductionOn p N.diag
  dist_comm p q := Quotient.inductionOn₂ p q N.comm
  dist_triangle p q r := by
    refine Quotient.inductionOn₃ p q r ?_
    exact N.tri
  eq_of_dist_eq_zero {p q} := by
    refine Quotient.inductionOn₂ p q ?_
    exact fun _ _ h => Quotient.sound h

theorem realized {x y : X} {r : ℝ} (h : N.leg x y r) :
    dist (N.point x) (N.point y) ≤ r := N.le (.one h)

theorem identify {x y : X} (h : N.leg x y 0) : N.point x = N.point y :=
  dist_le_zero.mp (N.realized h)

variable {N} {M : Net X}
theorem carry (e : X → X) (h : ∀ x y r, N.leg x y r → M.leg (e x) (e y) r)
    (x y : X) : M.gap (e x) (e y) ≤ N.gap x y := by
  refine le_csInf (N.connected x y : (N.costs x y).Nonempty) ?_
  intro r hr
  apply M.le
  change Chain N.leg x y r at hr
  induction hr with
  | stay => exact .stay _
  | one a => exact .one (h _ _ _ a)
  | back _ b => exact .back b
  | join _ _ a b => exact .join a b

def transport (e : X ≃ X) (h : ∀ x y r, N.leg x y r ↔ M.leg (e x) (e y) r) :
    N.Space ≃ᵢ M.Space := by
  have eq (x y : X) : M.gap (e x) (e y) = N.gap x y := by
    refine le_antisymm (carry e (fun i j r => (h i j r).mp) x y) ?_
    have a (i j : X) (r : ℝ) : M.leg i j r → N.leg (e.symm i) (e.symm j) r := by
      rw [h,e.apply_symm_apply,e.apply_symm_apply]
      exact id
    simpa only [e.symm_apply_apply] using carry e.symm a (e x) (e y)
  have z (x y : X) : N.zero x y ↔ M.zero (e x) (e y) := by
    change N.gap x y = 0 ↔ M.gap (e x) (e y) = 0
    rw [eq]
  refine ⟨Quotient.congr e z,Isometry.of_dist_eq ?_⟩
  intro p q
  refine Quotient.inductionOn₂ p q ?_
  exact eq

#print axioms transport
end Net
end
end Klein.Hexagonal
