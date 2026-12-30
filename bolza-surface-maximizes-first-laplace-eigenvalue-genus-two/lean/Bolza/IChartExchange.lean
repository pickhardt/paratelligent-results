import IChartQuintic
import IChartRigidity

/-! # Hyperelliptic exchange in the disk atlas

The involution changes the sign of the ordinate in both patches.
Apply the analytic change-of-parameter lemma at its image, then use
compactness and the disk metric to identify the lift with a rotation.
-/
namespace Bolza.Crossing.Forward
open Filter Topology Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 18000

def deck (Y : Geo.Quintic) : Y.Curve → Y.Curve
  | none => none
  | some x => some ⟨(x.val.1,-x.val.2),by
      change (-x.val.2)^2 = Y.f x.val.1
      rw [neg_sq,x.property]⟩

theorem involution (Y : Geo.Quintic) : Function.Involutive (deck Y) := by
  rintro (_|⟨⟨z,w⟩,h⟩)
  · rfl
  · simp [deck]

theorem opposite (Y : Geo.Quintic) (z w : ℂ) (h : w^2 = Y.f z) :
    deck Y (Y.aff (z,w)) = Y.aff (z,-w) := by
  rw [Y.aff_eq (z,w) h,Y.aff_eq (z,-w) (show (-w)^2 = Y.f z by rwa [neg_sq])]
  rfl

theorem reciprocal_opposite (Y : Geo.Quintic) (u v : ℂ) (h : v^2 = Y.rev u) :
    deck Y (Y.inf (u,v)) = Y.inf (u,-v) := by
  by_cases n : u = 0
  · simp [Geo.Quintic.inf,n,deck]
  · simp only [Geo.Quintic.inf,if_neg n,neg_div]
    exact opposite Y _ _ (reciprocal n h)

variable {Y : Geo.Quintic} {p : Y.Curve → ℂ → Y.Curve}
    (c : Tube.Centered p) (a : Forward Y p)
include c a

theorem affine_lift (z w : ℂ) (h : w^2 = Y.f z) :
    ∃ Z : ℂ → ℂ, AnalyticAt ℂ Z 0 ∧ Z 0 = 0 ∧
      ∀ᶠ r in 𝓝 (0:ℂ), deck Y (p (Y.aff (z,w)) r) = p (deck Y (Y.aff (z,w))) (Z r) := by
  rw [opposite Y z w h]
  obtain ⟨u,v,f,g,k,l,e,m⟩ := affine c a z w h
  obtain ⟨U,V,F,G,K,L,E,M⟩ := affine c a z (-w) (by rwa [neg_sq])
  obtain ⟨B,o,t⟩ := c.op (Y.aff (z,-w))
  have j : InjOn (p (Y.aff (z,-w))) B.source := t ▸ B.injOn
  obtain ⟨Z,A,b,r⟩ := Parameter.change (B.open_source.mem_nhds o) j F G E M
    (Y.analytic_f _) (Y.simple _) f (V := fun s => -v s) g.neg (by
      filter_upwards [e] with s i
      rwa [neg_sq]) (k.trans K.symm) (by simp only [l,L])
  refine ⟨Z,A,b,?_⟩
  filter_upwards [m,e,r] with s H b R
  rw [H,opposite Y _ _ b,R]

theorem north_lift :
    ∃ Z : ℂ → ℂ, AnalyticAt ℂ Z 0 ∧ Z 0 = 0 ∧
      ∀ᶠ r in 𝓝 (0:ℂ), deck Y (p none r) = p (deck Y none) (Z r) := by
  obtain ⟨u,v,f,g,k,l,e,m⟩ := north c a
  obtain ⟨B,o,t⟩ := c.op none
  have j : InjOn (p none) B.source := t ▸ B.injOn
  obtain ⟨Z,A,b,r⟩ := Parameter.change (B.open_source.mem_nhds o) j f g e m
    (Y.analytic_rev _) (by rw [k,Y.rev_deriv]; exact fun _ => one_ne_zero)
    f (V := fun s => -v s) g.neg (by
      filter_upwards [e] with s i
      rwa [neg_sq]) rfl (by simp only [l,neg_zero])
  refine ⟨Z,A,b,?_⟩
  filter_upwards [m,e,r] with s H b R
  rw [H,reciprocal_opposite Y _ _ b]
  exact R.symm

theorem lift (x : Y.Curve) :
    ∃ Z : ℂ → ℂ, AnalyticAt ℂ Z 0 ∧ Z 0 = 0 ∧
      ∀ᶠ r in 𝓝 (0:ℂ), deck Y (p x r) = p (deck Y x) (Z r) := by
  rcases x with _|⟨⟨z,w⟩,h⟩
  · exact north_lift c a
  · rw [← Y.aff_eq (z,w) h]
    exact affine_lift c a z w h

theorem rotation (x : Y.Curve) :
    ∃ r : ℂ, ‖r‖ = 1 ∧ ∀ᶠ u in 𝓝 (0:ℂ), deck Y (p x u) = p (deck Y x) (r*u) := by
  choose Z A b h using lift c a
  exact DiskMap.rotation c A b h (involution Y) x

#print axioms rotation
end
end Bolza.Crossing.Forward
