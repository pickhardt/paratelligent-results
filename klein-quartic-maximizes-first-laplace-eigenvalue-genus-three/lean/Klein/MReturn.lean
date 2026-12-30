import MSlide
import MDevelopment

/-! Keep the terminal crossing in the chosen period. The arc that
ends at the first crossing starts one directed period earlier. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 38000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
  {a : Anchored D} {g c q : Mark.L} {rank : ℕ → ℕ} {B : Connector D c rank}

namespace Joint

theorem move_period (J : Frames a) (i : ℕ) (e : ℤ) (z : ℝ) :
    move J (D.axis i ^ e) (line a i (z - (e:ℝ)*l i)) = line a i z := by
  have h (r : ℝ) : move J (D.axis i ^ e) (line a i r) = line a i (r + (e:ℝ)*l i) := by
    apply Subtype.ext
    change (J.T _).L (a.coding.lifted i r) = a.coding.lifted i (r + (e:ℝ)*l i)
    rw [J.act,←a.coding.atPoint i r,←a.coding.atPoint i (r + (e:ℝ)*l i),
      sheet_laps,a.coding.compose,←zsmul_eq_mul,(C.primitive i).zsmul e]
    rfl
  rw [h,sub_add_cancel]

def previousTime (e : ℤ) (L : ℝ) (w : Mark.L) (p : ℕ) (z : ℝ) :=
  if (back w p).tail = [] then z - e*L else z

theorem back_to_gate (J : Frames a) {i : ℕ} {e : ℤ} {w : Mark.L} {p : ℕ}
    {z : ℝ} {v : Sky} {f : D.Γ}
    (h : move J f v = line a i (previousTime e (l i) w p z)) :
    move J (returnMap D i e w p f) v = line a i z := by
  by_cases b : (back w p).tail = []
  · rw [previousTime,if_pos b] at h
    rw [returnMap,if_pos b,move_mul,h,move_period]
  · simpa only [returnMap,previousTime,if_neg b] using h

variable [TopologicalSpace C.Point]

def SlideAt (J : Frames a) (B : Connector D c rank) (t : ℕ) (e : ℤ) (k : ℕ) : Prop :=
  let w := itineraryOf c t
  let j := circuitOf c t
  let p := prev w k
  let time := whenAt C rank c t e
  Slides J (rank t) (rank p) (rank k) ((B.segment j p)⁻¹ * B.arm j p) (B.arm j k)
    (previousTime e (l (rank t)) w p (time p)) (time k)

theorem SlideAt.place {J : Frames a} {t k : ℕ} {e : ℤ}
    (h : SlideAt J B t e k) (cov : IsCoveringMap (down a)) : LocalArc a B t e k := by
  unfold SlideAt at h
  dsimp only at h
  obtain ⟨f,b,d,left,right⟩ := Slides.align h cov
  refine ⟨f,d,b,toHit J right,toHit J ?_⟩
  rw [mul_assoc,move_mul]
  rw [move_mul] at left
  exact back_to_gate J left

#print axioms SlideAt.place
end Joint
end
end Klein.Pants.Weave.Paving
