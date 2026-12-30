import RealQuintic

/-! Canonical topology on the compactified quintic.

Use the final topology from the finite and reciprocal loci. Restricting
each coordinate to the closed unit disk still gives a cover. Both pieces
are compact. A bijective realization continuous in both charts is
therefore a homeomorphism whenever the target is Hausdorff. -/
namespace Bolza.Geo.Quintic
open PC PC.Parameters Set Metric Topology
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 5000

def locusOf (f : ℂ → ℂ) := {p : ℂ × ℂ | p.2 ^ 2 = f p.1}
def diskOf (f : ℂ → ℂ) := {p : ℂ × ℂ | ‖p.1‖ ≤ 1 ∧ p.2 ^ 2 = f p.1}

theorem compact_disk {f : ℂ → ℂ} (hf : Continuous f) : IsCompact (diskOf f) := by
  let P : ℂ → ℂ → ℂ := fun _ => f
  have hp : Continuous (Function.uncurry P) := hf.comp continuous_snd
  have hk := compact_piece hp (param := id) continuous_id (isCompact_singleton (x := (0:ℂ)))
  have e : Prod.snd '' piece P id {0} = diskOf f := by
    ext p
    constructor
    · rintro ⟨⟨z,r⟩,h,rfl⟩
      exact h.2
    · intro h
      exact ⟨(0,p),⟨rfl,h.1,h.2⟩,rfl⟩
  rw [← e]
  exact hk.image continuous_snd

variable (q : Quintic)

theorem continuous_f : Continuous q.f := by
  obtain ⟨a,b,c,d,e,h⟩ := q.monic
  rw [funext h]
  fun_prop

theorem continuous_rev : Continuous q.rev := by
  obtain ⟨a,b,c,d,e,h⟩ := q.monic
  have r : q.rev = fun u => u + a*u^2 + b*u^3 + c*u^4 + d*u^5 + e*u^6 := by
    funext u
    by_cases k : u = 0
    · simp [k,rev]
    have cancel (m n : ℕ) (e : m+n=6) : u^6 * (u⁻¹)^n = u^m := by
      rw [← e,pow_add,inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero n k),mul_one]
    rw [rev,h]
    linear_combination cancel 1 5 rfl + a * cancel 2 4 rfl +
      b * cancel 3 3 rfl + c * cancel 4 2 rfl + d * cancel 5 1 rfl
  rw [r]
  fun_prop

def front (p : locusOf q.f) : q.Curve := q.aff p
def back (p : locusOf q.rev) : q.Curve := q.inf p

instance topology : TopologicalSpace q.Curve :=
  TopologicalSpace.coinduced q.front inferInstance ⊔
  TopologicalSpace.coinduced q.back inferInstance

theorem open_iff (U : Set q.Curve) :
    IsOpen U ↔ IsOpen (q.front ⁻¹' U) ∧ IsOpen (q.back ⁻¹' U) := Iff.rfl

theorem aff_continuous : ContinuousOn q.aff (locusOf q.f) := by
  apply continuousOn_iff_continuous_restrict.mpr
  exact continuous_def.mpr (fun U hU => ((q.open_iff U).mp hU).1)

theorem inf_continuous : ContinuousOn q.inf (locusOf q.rev) := by
  apply continuousOn_iff_continuous_restrict.mpr
  exact continuous_def.mpr (fun U hU => ((q.open_iff U).mp hU).2)

theorem disk_cover : q.aff '' diskOf q.f ∪ q.inf '' diskOf q.rev = univ := by
  apply eq_univ_iff_forall.mpr
  intro v
  cases v with
  | none =>
    refine Or.inr ⟨(0,0),⟨?_,?_⟩,?_⟩
    · simp
    · simp [rev]
    · simp [inf]
  | some p =>
    obtain ⟨⟨x,y⟩,h⟩ := p
    change y^2 = q.f x at h
    by_cases hx : ‖x‖ ≤ 1
    · exact Or.inl ⟨(x,y),⟨hx,h⟩,q.aff_eq _ h⟩
    have hpos := lt_of_not_ge hx
    have nz := norm_pos_iff.mp (zero_lt_one.trans hpos)
    refine Or.inr ⟨(x⁻¹,y/x^3),⟨?_,?_⟩,?_⟩
    · change ‖x⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hpos.le
    · change (y/x^3)^2 = q.rev x⁻¹
      rw [div_pow,h,rev,inv_inv,inv_pow,← pow_mul]
      field_simp
    · simp only [inf,if_neg (inv_ne_zero nz),inv_inv,
        show y/x^3/(x⁻¹)^3 = y by field_simp]
      exact q.aff_eq (x,y) h

instance compact : CompactSpace q.Curve := by
  constructor
  rw [← q.disk_cover]
  exact ((compact_disk q.continuous_f).image_of_continuousOn
    (q.aff_continuous.mono fun _ h => h.2)).union
    ((compact_disk q.continuous_rev).image_of_continuousOn
      (q.inf_continuous.mono fun _ h => h.2))

/-- The model supplied by the final topology itself. -/
def canonical : q.Charts q.Curve where
  point := Equiv.refl _
  aff_cont := q.aff_continuous
  inf_cont := q.inf_continuous

namespace Charts
variable {q} {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W] (d : q.Charts Z)

theorem continuous_point : Continuous d.point := by
  have h₁ : Continuous (d.point ∘ q.front) :=
    continuousOn_iff_continuous_restrict.mp d.aff_cont
  have h₂ : Continuous (d.point ∘ q.back) :=
    continuousOn_iff_continuous_restrict.mp d.inf_cont
  exact continuous_def.mpr (fun U hU =>
    (q.open_iff _).mpr ⟨hU.preimage h₁,hU.preimage h₂⟩)

def homeo [T2Space Z] : q.Curve ≃ₜ Z :=
  d.point.toHomeomorphOfContinuousClosed d.continuous_point d.continuous_point.isClosedMap

theorem homeo_toEquiv [T2Space Z] : d.homeo.toEquiv = d.point := rfl

def transition [T2Space Z] [T2Space W] (e : q.Charts W) : Z ≃ₜ W :=
  d.homeo.symm.trans e.homeo

theorem transition_point [T2Space Z] [T2Space W] (e : q.Charts W) (x : q.Curve) :
    d.transition e (d.point x) = e.point x := by
  change e.point (d.point.symm (d.point x)) = _
  rw [Equiv.symm_apply_apply]

#print axioms compact
#print axioms homeo
#print axioms transition_point
end Charts
end
end Bolza.Geo.Quintic
