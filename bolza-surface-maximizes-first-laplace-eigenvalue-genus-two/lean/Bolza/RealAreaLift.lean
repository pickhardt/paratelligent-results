import RealAreaPoint
import RealMetric

/-! A biholomorphism of the two-chart curve acts measurably in the
affine coordinates with infinity adjoined. Away from infinity and its
preimage, the ambient analytic representatives give continuity in the
ordinary affine topology. Only two singletons are then left to check. -/
namespace Bolza.Geo.SheetArea
open MeasureTheory PeriodSym.Curve GeoProducts Set Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
attribute [local instance] pointSpace

private def affine (p : Point) : Coord := (abscissa p, ordinate p)
private def via (i : Bool) (z : Coord) : Coord := if i then reciprocal z else z

private theorem enter {D : Type} [TopologicalSpace D] {s : D → Point}
    (finite : ∀ a, s a ≠ none) (cont : Continuous (fun a => affine (s a)))
    {i : Bool} {a : D} {z : Coord} (h : Coordinates i (s a) z) :
    Tendsto (fun b => via i (affine (s b))) (𝓝 a) (𝓝 z) ∧
    ∀ᶠ b in 𝓝 a, Coordinates i (s b) (via i (affine (s b))) := by
  have k := finite a
  generalize e : s a = p at h k
  cases h with
  | pole => exact (k rfl).elim
  | base p =>
    constructor
    · have d := cont.continuousAt (x := a) |>.tendsto
      rw [e] at d
      exact d
    · filter_upwards with b
      cases t : s b with
      | none => exact (finite b t).elim
      | some p => exact .base p
  | other p hp =>
    have ne : (affine (s a)).1 ≠ 0 := by rw [e]; exact hp
    constructor
    · have d := (reciprocal_analytic (z := affine (s a)) ne).continuousAt.tendsto.comp
        (cont.continuousAt (x := a)).tendsto
      rw [e] at d
      exact d
    · filter_upwards [cont.fst.continuousAt.eventually_ne ne] with b hb
      cases t : s b with
      | none => exact (finite b t).elim
      | some p =>
        change (affine (s b)).1 ≠ 0 at hb
        rw [t] at hb
        exact .other p hb

private theorem leave {i : Bool} {p : Point} {z : Coord} (n : p ≠ none)
    (h : Coordinates i p z) : ContinuousAt (via i) z ∧ via i z = affine p := by
  cases h with
  | pole => exact (n rfl).elim
  | base p => exact ⟨continuousAt_id,rfl⟩
  | other p hp =>
    exact ⟨(reciprocal_analytic (z := reciprocal (p.x,p.y))
      (one_div_ne_zero hp)).continuousAt,reciprocal_twice (z := (p.x,p.y)) hp⟩

private theorem affine_continuous {D : Type} [TopologicalSpace D] {s : D → Point}
    (finite : ∀ a, s a ≠ none) (cont : Continuous (fun a => affine (s a)))
    {g : Point → Point} (h : ∀ p, AnalyticLiftAt g p) (out : ∀ a, g (s a) ≠ none) :
    Continuous (fun a => affine (g (s a))) := by
  rw [continuous_iff_continuousAt]
  intro a
  obtain ⟨i,j,z,A,hz,ha,ht⟩ := h (s a)
  obtain ⟨t,u⟩ := enter finite cont hz
  obtain ⟨d,e⟩ := leave (out a) (ht.self_of_nhds _ hz)
  have v := d.tendsto.comp (ha.continuousAt.tendsto.comp t)
  rw [e] at v
  apply v.congr'
  filter_upwards [u,t.eventually ht] with b hb hh
  exact (leave (out b) (hh _ hb)).2

theorem lift_measurable {g : Point ≃ Point} (hg : ∀ p, AnalyticLiftAt g p) :
    Measurable g := by
  letI : MeasurableSingletonClass Point := ⟨singleton⟩
  let E : Set Point := {none,g.symm none}
  apply measurable_of_measurable_on_compl_finite E (by simp [E])
  let s : ↥(Eᶜ : Set Point) → Point := Subtype.val
  have finite (a : ↥(Eᶜ : Set Point)) : s a ≠ none := by
    intro h
    exact a.property (Or.inl h)
  have out (a : ↥(Eᶜ : Set Point)) : g (s a) ≠ none := by
    intro h
    exact a.property (Or.inr (g.eq_symm_apply.mpr h))
  letI : TopologicalSpace ↥(Eᶜ : Set Point) := TopologicalSpace.induced (fun a : ↥(Eᶜ : Set Point) => affine (s a)) inferInstance
  have m : Measurable (fun a : ↥(Eᶜ : Set Point) => affine (s a)) :=
    (pointX.prodMk pointY).comp measurable_subtype_coe
  letI : OpensMeasurableSpace ↥(Eᶜ : Set Point) := by
    constructor
    rw [borel_comap,← BorelSpace.measurable_eq]
    exact m.comap_le
  have c : Continuous (fun a : ↥(Eᶜ : Set Point) => affine (s a)) := continuous_induced_dom
  have v := affine_continuous finite c hg out
  rw [point_iff]
  have e : (coordinates ∘ (Eᶜ : Set Point).restrict g) = fun a : ↥(Eᶜ : Set Point) => (false,affine (g (s a))) := by
    funext a
    change coordinates (g (s a)) = _
    cases h : g (s a) with
    | none => exact (out a h).elim
    | some p => rfl
  rw [e]
  exact measurable_const.prodMk v.measurable

def move (g : Point ≃ Point) (hg : Biholomorphic g) : Point ≃ᵐ Point where
  toEquiv := g
  measurable_toFun := lift_measurable (fun p => (hg p).1)
  measurable_invFun := lift_measurable (g := g.symm) (fun p => (hg p).2)

theorem metric {μ : Measure Point} {ρ : Point → ℝ}
    (area : μ.real Set.univ = 4*Real.pi)
    (map : ∀ g : Point ≃ Point, Biholomorphic g → Measure.map g μ = μ)
    (length : ∀ g : Point ≃ Point, Biholomorphic g → ∀ f : ℂ → ℂ, Covers g f →
      ∀ᵐ x ∂μ, ρ x = ‖deriv f (abscissa x)‖^2 * ρ (g x)) :
    MetricInvariance μ ρ where
  area := area
  invariant g hg := ⟨move g hg,fun _ => rfl,⟨(move g hg).measurable,map g hg⟩,length g hg⟩

#print axioms lift_measurable
#print axioms metric
end
end Bolza.Geo.SheetArea
