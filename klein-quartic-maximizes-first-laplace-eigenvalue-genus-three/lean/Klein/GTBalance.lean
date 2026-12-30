import Cluster
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-! After one averaging step two lengths agree. On these triples the
next step halves the distance of the exceptional length to the mean.
Minimize that distance on a compact sublevel set. -/
namespace Klein.Torus
open Real Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2700000
set_option maxRecDepth 20000

def box := Icc (1.9632 : ℝ) 2.115
def angle (a b c : ℝ) := (cosh b * cosh c - cosh a) / (sinh b * sinh c)
def pair (J : ℝ → ℝ) (a b c : ℝ) :=
  J (angle a b c) + J (angle b a c) + J (angle c a b)

theorem swap (a b c : ℝ) : angle a b c = angle a c b := by
  unfold angle
  rw [mul_comm (cosh b), mul_comm (sinh b)]

theorem rot (J : ℝ → ℝ) (a b c : ℝ) : pair J a b c = pair J c a b := by
  unfold pair
  rw [swap a b c, swap b a c]
  ring

theorem mid {a b : ℝ} (ha : a ∈ box) (hb : b ∈ box) : (a+b)/2 ∈ box := by
  obtain ⟨h,k⟩ := ha
  obtain ⟨p,q⟩ := hb
  exact ⟨by linarith,by linarith⟩

theorem angleCont {s : Set ℝ} {a b c : ℝ → ℝ}
    (ha : ContinuousOn a s) (hb : ContinuousOn b s) (hc : ContinuousOn c s)
    (b0 : ∀ x ∈ s, b x ∈ box) (c0 : ∀ x ∈ s, c x ∈ box) :
    ContinuousOn (fun x => angle (a x) (b x) (c x)) s := by
  have pos {x : ℝ} (h : x ∈ box) : 0 < sinh x := sinh_pos_iff.mpr (lt_of_lt_of_le (by norm_num) h.1)
  exact (((Real.continuous_cosh.comp_continuousOn hb).mul (Real.continuous_cosh.comp_continuousOn hc)).sub (Real.continuous_cosh.comp_continuousOn ha)).div ((Real.continuous_sinh.comp_continuousOn hb).mul (Real.continuous_sinh.comp_continuousOn hc))
    (fun x hx => (mul_pos (pos (b0 x hx)) (pos (c0 x hx))).ne')

theorem balance {J : ℝ → ℝ} (cj : Continuous J)
    (step : ∀ a b c : ℝ, a ∈ box → b ∈ box → c ∈ box →
      pair J ((a+b)/2) ((a+b)/2) c ≤ pair J a b c)
    {a b c : ℝ} (ha : a ∈ box) (hb : b ∈ box) (hc : c ∈ box) :
    let z := (a+b+c)/3
    3*J (angle z z z) ≤ pair J a b c := by
  let s := a+b+c
  let d := fun x : ℝ => (s-x)/2
  let K := box ∩ d ⁻¹' box
  have cd : Continuous d := by unfold d; fun_prop
  have comp : IsCompact K := isCompact_Icc.inter_right (isClosed_Icc.preimage cd)
  have dc : d c = (a+b)/2 := by unfold d s; ring
  have inC : c ∈ K := ⟨hc,show d c ∈ box from dc.symm ▸ mid ha hb⟩
  let F := fun x : ℝ => pair J (d x) (d x) x
  have cF : ContinuousOn F K := by
    have hx : ∀ x ∈ K, x ∈ box := fun _ h => h.1
    have hd : ∀ x ∈ K, d x ∈ box := fun _ h => h.2
    have u := cj.comp_continuousOn
      (angleCont cd.continuousOn cd.continuousOn continuousOn_id hd hx)
    have v := cj.comp_continuousOn
      (angleCont continuousOn_id cd.continuousOn cd.continuousOn hd hd)
    exact (u.add u).add v
  let L := K ∩ F ⁻¹' Iic (F c)
  have sub : IsCompact L := comp.of_isClosed_subset (comp.isClosed.isClosed_le cF (continuousOn_const (c:= F c))) inter_subset_left
  obtain ⟨y,hy,near⟩ := sub.exists_isMinOn ⟨c,inC,show F c ≤ F c from le_rfl⟩
    (show ContinuousOn (fun t : ℝ => (3*t-s)^2) L by fun_prop)
  have dy : d y ∈ box := hy.1.2
  have dev : d (d y) = (y+d y)/2 := by unfold d; ring
  have hit : d y ∈ L := by
    refine ⟨⟨dy,show d (d y) ∈ box from dev.symm ▸ mid hy.1.1 dy⟩, ?_⟩
    change F (d y) ≤ F c
    refine le_trans ?_ (show F y ≤ F c from hy.2)
    unfold F
    rw [dev, rot J (d y) (d y) y]
    exact step _ _ _ hy.1.1 dy dy
  have key : (3*y-s)^2 ≤ (3*d y-s)^2 := near hit
  unfold d at key
  have eq : 3*y-s = 0 := by
    by_contra hn
    have ident : (3*((s-y)/2)-s)^2 = (3*y-s)^2/4 := by ring
    rw [ident] at key
    exact (not_le_of_gt (div_lt_self (sq_pos_of_ne_zero hn) (by norm_num : (1:ℝ) < 4))) key
  have h₀ : y = (a+b+c)/3 := by unfold s at eq; linarith
  have h₁ : d y = y := by unfold d; linarith
  have h : F y ≤ F c := hy.2
  unfold F at h
  rw [h₁,dc,h₀] at h
  refine le_trans ?_ (h.trans (step _ _ _ ha hb hc))
  unfold pair
  exact le_of_eq (by ring)

#print axioms balance
end
end Klein.Torus
