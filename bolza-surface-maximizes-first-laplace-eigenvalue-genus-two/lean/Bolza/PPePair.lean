import PPeResidue
import NPeriodFrame

/-! # Detecting a first-kind coefficient from its periods

Isotropy places the class in the monic plane. Subtracting the two
pairing formulas then identifies the coefficients on the two sheets.
-/
namespace Bolza.Geo
open PC PC.Bilinear PeriodHodge MeasureTheory PeriodSym.Curve GeoProducts Filter Topology
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 14000

namespace SheetPair
variable {f g : Diff} {z : Ambient}

private theorem relation_sub
    (hff : Relation P f f z z) (hfg : Relation P f g z z)
    (hgf : Relation P g f z z) (hgg : Relation P g g z z) :
    Relation P (f - g) (f - g) 0 0 := by
  intro b
  have eq : density P (f - g) (f - g) b = fun x =>
      (density P f f b x - density P f g b x) -
      (density P g f b x - density P g g b x) := by
    funext x
    cases b
    · simp [zero]
    · simp only [density,mix,Pi.sub_apply,map_sub]
      ring
  rw [eq]
  have h₁ := (hff b).1.sub (hfg b).1
  have h₂ := (hgf b).1.sub (hgg b).1
  refine ⟨h₁.sub h₂,?_⟩
  have H := integral_sub h₁ h₂
  simp only [Pi.sub_apply,integral_sub (hff b).1 (hfg b).1,
    integral_sub (hgf b).1 (hgg b).1,← (hff b).2,← (hfg b).2,
    ← (hgf b).2,← (hgg b).2,sub_self] at H
  rw [map_zero,LinearMap.zero_apply]
  exact H.symm

private theorem relation_zero (h : Relation P f f 0 0) :
    ∀ᵐ x : ℂ, ∀ y : ℂ, y^2 = P x → f x y = 0 := by
  let M := fun x => ‖f x (root P x)‖^2 + ‖f x (-root P x)‖^2
  have n (x) : 0 ≤ M x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have eq : M = fun x => (-1/2:ℝ) * RCLike.im (density P f f true x) := by
    funext x
    change _ = (-1/2:ℝ) * (density P f f true x).im
    simp only [M,density,mix,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    simp [-Complex.ofReal_pow]
    ring
  have e : ∫ x, M x = 0 := by
    rw [eq,integral_const_mul,integral_im (h true).1,← (h true).2]
    rw [map_zero,LinearMap.zero_apply,map_zero,mul_zero]
  have fin : Integrable M := by rw [eq]; exact (h true).1.im.const_mul _
  filter_upwards [(integral_eq_zero_iff_of_nonneg n fin).mp e] with x hx
  intro y hy
  change ‖f x (root P x)‖^2 + ‖f x (-root P x)‖^2 = 0 at hx
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hy.trans (root_sq P x).symm) with rfl|rfl
  · exact norm_eq_zero.mp (by nlinarith only [hx,sq_nonneg ‖f x (-root P x)‖])
  · exact norm_eq_zero.mp (by nlinarith only [hx,sq_nonneg ‖f x (root P x)‖])

theorem relation_ae
    (hff : Relation P f f z z) (hfg : Relation P f g z z)
    (hgf : Relation P g f z z) (hgg : Relation P g g z z) :
    ∀ᵐ x : ℂ, ∀ y : ℂ, y^2 = P x → f x y = g x y := by
  filter_upwards [relation_zero (relation_sub hff hfg hgf hgg)] with x h
  exact fun y e => sub_eq_zero.mp (h y e)

end SheetPair

theorem PeriodFrame.columns_first (q : PeriodFrame) {f : Diff} {z : Ambient}
    (hf : FirstForm f) (hz : HasPeriods q.hom f z) :
    ∃ u v : ℂ, z = (q.paths Quintic.base).period (fun t => u + v*t) ∧
      ∀ᵐ x : ℂ, ∀ y : ℂ, y^2 = P x → f x y = (u + v*x) / y := by
  let p := q.paths Quintic.base
  have k : p.Pairing := q.pairing.of_primitives q.primitives Quintic.base
  have hz' := hz.vector
  have mem : Geo.cross z ∈ p.plane.dualAnnihilator := by
    apply (p.plane.mem_dualAnnihilator _).mpr
    intro w hw
    obtain ⟨g,hg,rfl⟩ := p.generators _ hw
    exact (q.pairing Quintic.base f (SheetPair.form g) z (p.period g) (.inr ⟨rfl,hf⟩) (.inl ⟨_,hg,rfl⟩) hz'
      (q.primitives.vector _ _ hg)).isotropic
  rw [← k.annihilator] at mem
  obtain ⟨w,hw,e⟩ := mem
  have h : z ∈ p.plane := (cross_injective e) ▸ hw
  rw [← k.columns_eq] at h
  obtain ⟨a,ea⟩ := h
  change p.period (fun t => a 0 + a 1*t) = z at ea
  subst z
  refine ⟨a 0,a 1,rfl,?_⟩
  let l := fun t : ℂ => a 0 + a 1*t
  have hg : Quintic.base.FirstKind l := Quintic.base.linear_first (a 0) (a 1)
  have g := q.primitives.vector _ _ hg
  exact SheetPair.relation_ae (f := f) (g := SheetPair.form l) (z := p.period l) (q.pairing.central hf hf hz hz)
    (q.pairing Quintic.base f (SheetPair.form l) (p.period l) (p.period l) (.inr ⟨rfl,hf⟩) (.inl ⟨_,hg,rfl⟩) hz' g)
    (q.pairing Quintic.base (SheetPair.form l) f (p.period l) (p.period l) (.inl ⟨_,hg,rfl⟩) (.inr ⟨rfl,hf⟩) g hz') (k _ _ hg hg)

#print axioms PeriodFrame.columns_first
end
end Bolza.Geo
