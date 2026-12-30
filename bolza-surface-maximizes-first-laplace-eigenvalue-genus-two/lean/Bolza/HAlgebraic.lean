import HPullForm
import HFormMeas
import HFormLocal

/-! # Constructing the elementary differentials in centered disk frames -/
namespace Bolza.Crossing
open Filter Topology Metric Poincare Poincare.Center MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 24000

variable {X : Geo.Moduli}

structure CurveCharts (M : Uniformized X) where
  meas : ∀ᶠ z in 𝓝 (0:ℂ), Measurable (fun x => M.cover x z)
  t : M.Y.Curve → ℂ
  charts : AffineCharts M.cover M.Y.f M.Y.aff t
  exchange : Exchange M.cover M.Y.f M.Y.aff
  finite : ∀ u, M.Y.f u = 0 → Ramified M.cover M.Y.f M.Y.aff (fun z => u+z^2)
  infinity : Ramified M.cover M.Y.f M.Y.aff (fun z => (z^2)⁻¹)
  lifts : AlgebraicDisks M

namespace CurveCharts
variable {M : Uniformized X} (s : CurveCharts M) (i : Fin 2)

def germ (x : M.Y.Curve) : ℂ → ℂ :=
  (pull_first s.charts (M.Y.elementary i) s.lifts x).choose

def value (x : M.Y.Curve) : ℂ := s.germ i x 0

theorem reads (x : M.Y.Curve) :
    AnalyticAt ℂ (s.germ i x) 0 ∧
    ∀ᶠ w in 𝓝 (0:ℂ), ReadsForm M s.t (fun z => if i = 0 then 1 else z) x w (s.germ i x w) :=
  (pull_first s.charts (M.Y.elementary i) s.lifts x).choose_spec

theorem values (z w : ℂ) (h : w^2 = M.Y.f z) (n : w ≠ 0) :
    s.value i (M.Y.aff (z,w)) = s.t (M.Y.aff (z,w)) * (if i = 0 then 1 else z) / w := by
  have e := (s.reads i (M.Y.aff (z,w))).2.self_of_nhds z w h n (M.centered.center _)
  rwa [transition_at_origin,one_mul] at e

theorem local_form (x : M.Y.Curve) :
    AnalyticAt ℂ (diskForm M.centered (s.value i) x) 0 := by
  obtain ⟨a,e⟩ := s.reads i x
  apply a.congr
  have h := punctured_regular M x
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h,e] with u r q
  by_cases b : u = 0
  · subst u
    rw [diskForm_zero]
    rfl
  obtain ⟨z,w,p,n,k⟩ := r b
  rw [q z w p n k,diskForm,k,s.values i z w p n]

def elementary : OneForm M.centered where
  value := s.value i
  measurable := measurable_form M s.charts s.meas (s.value i) i (s.values i)
  hol := extend_form M.centered _ (s.local_form i)

def raw : RawCurve M :=
  ⟨s.meas,s.t,s.charts,s.exchange,s.finite,s.infinity,s.elementary,fun z w h n j => s.values j z w h n⟩

#print axioms raw
end CurveCharts
end
end Bolza.Crossing
