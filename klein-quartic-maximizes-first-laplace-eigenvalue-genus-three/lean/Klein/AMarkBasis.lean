import MWMarking

/-! # Primitive words and integer homology on one handle

Generation is expressed by induction into sets closed under the group
operations. The external rank-two facts concern changes of generating
pair and the kernel of the action on abelianization. -/
namespace Klein.Spline.Deck.Patches.Window
open Real Axis Primitive.Lifted Klein.Pf.Homology Darts
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5100000
set_option maxRecDepth 32000

namespace Handle
variable {H : Type} [Group H] {g h : H}

def generate (g h : H) :=
  ∀ P : H → Prop, P 1 → (∀ x y, P x → P y → P (x*y)) →
    (∀ x, P x → P x⁻¹) → P g → P h → ∀ x, P x

def primary (g : H) := ∃ h, generate g h

theorem primary.reverse (e : primary g) : primary g⁻¹ := by
  obtain ⟨h,d⟩ := e
  refine ⟨h,?_⟩
  intro P e m i x y
  exact d P e m i (by simpa only [inv_inv] using i _ x) y

theorem generate.product (d : generate g h) : primary (g*h) := by
  refine ⟨h,?_⟩
  intro P e m i x y
  exact d P e m i (by simpa only [mul_inv_cancel_right] using m _ _ x (i _ y)) y

theorem generate.difference (d : generate g h) : primary (g*h⁻¹) := by
  refine ⟨h,?_⟩
  intro P e m i x y
  exact d P e m i (by simpa only [inv_mul_cancel_right] using m _ _ x y) y

structure Homology (H : Type) [Group H] where
  ab : H → Coordinates
  add : ∀ x y, ab (x*y) = ab x + ab y
  a : H
  b : H
  basis : generate a b
  orientation : intersection (ab a) (ab b) = 1
  change : ∀ x y, generate x y → ∃ f : H ≃* H, f a = x ∧ f b = y
  kernel : ∀ f : H ≃* H, (∀ x, ab (f x) = ab x) → ∃ t, ∀ x, t*x = f x*t

namespace Homology
variable (D : Homology H)

def slope (v : Coordinates) : Slope :=
  (intersection v (D.ab D.b),intersection (D.ab D.a) v)

theorem identity : D.ab 1 = 0 := by
  have h := D.add 1 1
  simpa only [one_mul,left_eq_add] using h

theorem reverse (x : H) : D.ab x⁻¹ = -D.ab x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← D.add,inv_mul_cancel,D.identity]

theorem embed_add (A B : Coordinates) (s t : Slope) :
    embed A B (s+t) = embed A B s + embed A B t := by
  ext i
  simp only [Pi.add_apply,embed,Prod.fst_add,Prod.snd_add]
  ring

theorem embed_neg (A B : Coordinates) (s : Slope) : embed A B (-s) = -embed A B s := by
  ext i
  simp only [Pi.neg_apply,embed,Prod.fst_neg,Prod.snd_neg]
  ring

theorem embed_sub (A B : Coordinates) (s t : Slope) :
    embed A B (s-t) = embed A B s - embed A B t := by
  rw [sub_eq_add_neg,embed_add,embed_neg,sub_eq_add_neg]

theorem expansion {u v : H} (d : generate u v) (x : H) :
    ∃ z, D.ab x = embed (D.ab u) (D.ab v) z := by
  apply d (fun g => ∃ z, D.ab g = embed (D.ab u) (D.ab v) z) _ _ _ _ _ x
  · refine ⟨(0,0),?_⟩; rw [D.identity]; ext i; simp [embed]
  · rintro u v ⟨s,hs⟩ ⟨t,ht⟩
    exact ⟨s+t,by rw [D.add,hs,ht,embed_add]⟩
  · rintro u ⟨s,hs⟩
    exact ⟨-s,by rw [D.reverse,hs,embed_neg]⟩
  · refine ⟨(1,0),?_⟩; ext i; simp [embed]
  · refine ⟨(0,1),?_⟩; ext i; simp [embed]

theorem retract (z : Slope) : D.slope (embed (D.ab D.a) (D.ab D.b) z) = z := by
  have h := D.orientation
  unfold intersection at h
  apply Prod.ext <;> simp only [slope,intersection,embed]
  · linear_combination z.1 * h
  · linear_combination z.2 * h

theorem recover (x : H) : D.ab x = embed (D.ab D.a) (D.ab D.b) (D.slope (D.ab x)) := by
  obtain ⟨s,hs⟩ := D.expansion D.basis x
  rw [hs,D.retract]
#print axioms recover
end Homology
end Handle
end
end Klein.Spline.Deck.Patches.Window

