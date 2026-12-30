import GTBalance

/-! Extend the interaction kernel beyond the angle range, for instance
by continuing its second derivative by tangent rays. The scalar tests
use only one slope bound and 17 derivative panels. -/
namespace Klein.Torus
open Real Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

structure Kernel where
  J : ℝ → ℝ
  p : ℝ → ℝ
  q : ℝ → ℝ
  dJ : ∀ x, HasDerivAt J (p x) x
  dp : ∀ x, HasDerivAt p (q x) x
  mono : MonotoneOn J (Ici 0)
  pmono : Monotone p
  qmono : MonotoneOn q (Ici 0)
  convex : ∀ m d, 2*q m ≤ q (m+d) + q (m-d)
  positive : 0 ≤ p 0.77
  flat : p 0.84 ≤ 1
  test : ∀ i : ℕ, i < 17 →
    4.9*p (0.77 + 0.003*i + 0.007) ≤ q (0.77 + 0.003*i)

theorem increase {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x)
    {a b : ℝ} (h₀ : a ≤ b) (hn : ∀ x, a ≤ x → x ≤ b → 0 ≤ g x) : f a ≤ f b := by
  rcases h₀.eq_or_lt with rfl|lt
  · exact le_rfl
  obtain ⟨x,⟨ha,hb⟩,e⟩ := exists_hasDerivAt_eq_slope f g lt
    (fun x _ => (h x).continuousAt.continuousWithinAt) (fun x _ => h x)
  have v := hn x ha.le hb.le
  rw [e, le_div_iff₀ (sub_pos.mpr lt),zero_mul] at v
  exact sub_nonneg.mp v

namespace Kernel
variable (k : Kernel)

theorem continuous : Continuous k.J := continuous_iff_continuousAt.mpr fun x => (k.dJ x).continuousAt

theorem tangent {x y : ℝ} (xy : x ≤ y) : k.J y - k.J x ≤ k.p y*(y-x) := by
  have v := increase (f:=fun t => t*k.p y - k.J t) (g:=fun t => k.p y - k.p t)
    (fun t => by simpa using ((hasDerivAt_id' t).mul_const (k.p y)).sub (k.dJ t))
    xy (fun t _ ht => sub_nonneg.mpr (k.pmono ht))
  dsimp only at v
  ring_nf at v ⊢
  linarith

theorem second (m : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    k.q m*t^2 ≤ k.J (m+t) + k.J (m-t) - 2*k.J m := by
  let H := fun x => k.p (m+x) - k.p (m-x) - 2*k.q m*x
  have h (x : ℝ) : HasDerivAt H (k.q (m+x) + k.q (m-x) - 2*k.q m) x := by
    have r := (k.dp (m+x)).comp x ((hasDerivAt_id' x).const_add m)
    have s := (k.dp (m-x)).comp x ((hasDerivAt_id' x).const_sub m)
    unfold H
    simpa [Function.comp_def,sub_eq_add_neg] using
      ((r.sub s).sub ((hasDerivAt_id' x).const_mul (2*k.q m)))
  let F := fun x => k.J (m+x) + k.J (m-x) - k.q m*x^2
  have f (x : ℝ) : HasDerivAt F (H x) x := by
    have r := (k.dJ (m+x)).comp x ((hasDerivAt_id' x).const_add m)
    have s := (k.dJ (m-x)).comp x ((hasDerivAt_id' x).const_sub m)
    unfold F H
    convert ((r.add s).sub (((hasDerivAt_id' x).pow 2).const_mul (k.q m))) using 1
    simp
    ring
  have u := increase f ht (fun x hx _ => by
    have a := increase h hx fun w _ _ => sub_nonneg.mpr (k.convex m w)
    simpa [H] using a)
  unfold F at u
  simp only [add_zero,sub_zero] at u
  linarith

theorem panel {m u : ℝ} (lo : 0.77 ≤ m) (hi : m ≤ 0.82) (mu : u ≤ m+0.004) :
    4.9*k.p u ≤ k.q m := by
  let i := ⌊((m-0.77)*1000)/3⌋₊
  have a : (i : ℝ) ≤ ((m-0.77)*1000)/3 := Nat.floor_le (by linarith)
  have b : ((m-0.77)*1000)/3 < (i : ℝ)+1 := Nat.lt_floor_add_one _
  have c : i < 17 := by
    have w : (i:ℝ) < 17 := by linarith
    exact_mod_cast w
  refine le_trans (mul_le_mul_of_nonneg_left (k.pmono ?_) (by norm_num)) ((k.test i c).trans ?_)
  · linarith
  · apply k.qmono
    · rw [Set.mem_Ici]
      positivity
    · exact (show 0 ≤ m by linarith)
    · linarith

theorem two {x y u : ℝ}
    (lo : 0.77 ≤ (x+y)/2) (hi : (x+y)/2 ≤ 0.82)
    (h : (x+y)/2 ≤ u) (s : u ≤ (x+y)/2+0.004)
    (r : 2*(u-(x+y)/2) ≤ 4.9*((x-y)/2)^2) :
    2*k.J u ≤ k.J x + k.J y := by
  let m := (x+y)/2
  let d := (x-y)/2
  have one : k.q m*d^2 ≤ k.J x + k.J y - 2*k.J m := by
    have q := k.second m (abs_nonneg d)
    rw [sq_abs] at q
    have a : m+d = x := by unfold m d; ring
    have b : m-d = y := by unfold m d; ring
    rcases le_total 0 d with v|v
    · rwa [abs_of_nonneg v,a,b] at q
    · rw [abs_of_nonpos v,← sub_eq_add_neg,sub_neg_eq_add,a,b,add_comm (k.J y)] at q
      exact q
  have a := k.tangent h
  have b := mul_le_mul_of_nonneg_left r (k.positive.trans (k.pmono (lo.trans h)))
  have c := mul_le_mul_of_nonneg_right (k.panel lo hi s) (sq_nonneg d)
  change k.J u - k.J m ≤ k.p u*(u-m) at a
  change k.p u*(2*(u-m)) ≤ k.p u*(4.9*d^2) at b
  change 4.9*k.p u*d^2 ≤ k.q m*d^2 at c
  linarith only [a,b,c,one]

#print axioms two
end Kernel
end
end Klein.Torus
