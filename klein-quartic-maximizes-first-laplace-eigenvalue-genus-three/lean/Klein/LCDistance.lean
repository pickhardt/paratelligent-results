import LCCut

/-! # Two unions of complementary regions

The distance coordinate is one function on the uncut surface. Mask
it on each side and truncate at the radius used by the cut test.
The two Euler deficits and the disjoint support come from this same cut. -/
namespace Klein.Primitive
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 24000

namespace Lifted
variable {l : ℕ → ℝ}

open MeasureTheory Set Collar

variable {X : Type} {n : ℕ} {b lam : ℝ} {W : Weak lam X}
def mask (r : X → ℝ) (side : X → Bool) (c : Bool) (x : X) :=
  if side x = c then min (r x) 0.9 else 0

structure Component (n : ℕ) (b : ℝ) where
  genus : ℕ
  count : ℕ
  area : ℝ
  gb : area = 2*π*((n:ℝ) + 2*((genus:ℝ)-count))
  positive : 0 < area
  feet : ℝ → ℝ
  meas : IntervalIntegrable feet volume 0 0.9
  valid : ∀ r ∈ Icc (0:ℝ) 0.9, 0 ≤ feet r ∧ feet r ≤ b

def Component.side (a : Component n b) : NormalSide n b where
  area := a.area
  positive := a.positive
  gaussBonnet := ⟨(a.genus:ℤ)-a.count,by push_cast;exact a.gb⟩
  feet := a.feet
  measurable := a.meas
  range := a.valid

structure Regions (W : Weak lam X) (n : ℕ) (b : ℝ) where
  r : X → ℝ
  nonneg : ∀ x, 0 ≤ r x
  side : X → Bool
  region : Bool → Component n b
  area : (region false).area + (region true).area = 8*π
  single : n=1 → ∀ c, (region c).count = 1
  markings : n=1 → ∀ c, (region c).genus = 1 → Nonempty (PrimitivePairs l b)
  coarea : ∀ c, ∀ f : ℝ → ℝ, Continuous f → f 0 = 0 →
    W.integral (f ∘ mask r side c) =
      (region c).area * f 0.9 +
      ∫ x in (0:ℝ)..0.9, (region c).feet x * ((f x - f 0.9) * cosh x)
  positive : ∀ c, ∀ f : ℝ → ℝ, Continuous f → f 0 = 0 → (∀ s ∈ Ioc (0:ℝ) 0.9, 0 < f s) →
    0 < W.integral (f ∘ mask r side c)
  eikonal : ∀ c, ∀ f d : ℝ → ℝ, (∀ s, HasDerivAt f (d s) s) → Continuous d → f 0 = 0 → d 0.9 = 0 →
    W.domain (f ∘ mask r side c) ∧
    W.energy (f ∘ mask r side c) = ∫ x in (0:ℝ)..0.9, (region c).feet x * (d x ^ 2 * cosh x)

namespace Regions
variable (q : Regions (l:=l) W n b)

def polar (c : Bool) : Polar W n b where
  side := (q.region c).side
  radius := mask q.r q.side c
  range x := by
    unfold mask
    split
    · exact ⟨le_min (q.nonneg x) (by norm_num),min_le_right ..⟩
    · norm_num
  coarea f h z := by
    change W.integral (f ∘ mask q.r q.side c) = _
    rw [q.coarea c f h z,sub_eq_add_neg,← intervalIntegral.integral_neg]
    congr 1
    apply congrArg (fun φ : ℝ → ℝ => ∫ x in (0:ℝ)..0.9, φ x)
    funext x
    simp only [Component.side]
    ring
  positive := q.positive c
  eikonal := q.eikonal c

theorem separate (x : X) : (q.polar true).radius x = 0 ∨ (q.polar false).radius x = 0 := by
  cases e : q.side x <;> simp [polar,mask,e]

theorem relation (h : n = 1) :
    (2*(q.region false).genus - 1) + (2*(q.region true).genus - 1) = 4 := by
  subst n
  have one (c) : 1 ≤ (q.region c).genus := by
    have u := (q.region c).positive
    rw [(q.region c).gb,q.single rfl] at u
    by_contra! bad
    rw [show (q.region c).genus=0 by omega] at u
    norm_num at u
    linarith [pi_pos]
  have e := q.area
  rw [(q.region false).gb,(q.region true).gb,q.single rfl,q.single rfl] at e
  have w : (q.region false).genus + (q.region true).genus = 3 := by
    apply Nat.cast_injective (R:=ℝ)
    apply mul_left_cancel₀ (by positivity : 4*π ≠ (0:ℝ))
    push_cast at e ⊢
    linear_combination e
  have x := one true
  have y := one false
  omega

#print axioms relation
end Regions

end Lifted
end
end Klein.Primitive
