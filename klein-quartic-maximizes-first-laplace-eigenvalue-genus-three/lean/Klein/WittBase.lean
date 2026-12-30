import Pfaffian
namespace Klein.Witt
open Klein.Pf

/-- An automorphism of the six-bit symplectic label space. Values on
arguments ≥64 play no role. -/
structure Isometry (f : Nat → Nat) : Prop where
  bound (x : Nat) (hx : x < 64) : f x < 64
  zero : f 0 = 0
  inj (x y : Nat) (hx : x < 64) (hy : y < 64) : f x = f y → x = y
  xor (x y : Nat) (hx : x < 64) (hy : y < 64) : f (x ^^^ y) = f x ^^^ f y
  form (x y : Nat) (hx : x < 64) (hy : y < 64) : cross (f x) (f y) = cross x y

theorem Isometry.pos {f : Nat → Nat} (a : Isometry f) (x : Nat) (h : 0 < x) (hx : x < 64) :
    0 < f x := by
  by_cases e : f x = 0
  · have q := a.inj x 0 hx (by decide) (e.trans a.zero.symm)
    omega
  · omega

theorem Isometry.comp {f g : Nat → Nat} (b : Isometry g) (a : Isometry f) :
    Isometry (g ∘ f) := by
  refine ⟨fun x hx => b.bound _ (a.bound x hx),by simp [a.zero,b.zero],
    fun x y hx hy e => a.inj x y hx hy (b.inj _ _ (a.bound x hx) (a.bound y hy) e),?_,?_⟩
  · intro x y hx hy
    simp only [Function.comp_apply,a.xor x y hx hy,b.xor _ _ (a.bound x hx) (a.bound y hy)]
  · intro x y hx hy
    simp only [Function.comp_apply,b.form _ _ (a.bound x hx) (a.bound y hy),a.form x y hx hy]

theorem identity : Isometry id := ⟨fun _ h => h,rfl,fun _ _ _ _ h => h,
  fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩

end Klein.Witt
