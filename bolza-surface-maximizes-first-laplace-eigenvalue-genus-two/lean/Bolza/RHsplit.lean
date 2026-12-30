import RSpan
import QMap
import QForms

/-! # Hodge splitting from four regular paths and a Betti bound

Extend the chosen lifts slightly past their endpoints to integrate
closed forms on the original paths. The first-kind pairing makes the
four harmonic modes span the period coordinates. The Betti bound then
forces a closed form and its harmonic representative to differ by an
exact form. This argument uses no homology coordinates for other curves.
-/
namespace Bolza.Geo
open PC PC.MarkedCycles PC.Bilinear MeasureTheory PeriodHodge PeriodSym.Curve GeoProducts SmoothH1
open Filter Topology Natural.Lift Set
open scoped ComplexConjugate
open private Bolza.Geo.unit_integral from QForms
open private Bolza.Geo.vertical Bolza.Geo.vertical_aff from IAllPeriods
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000

namespace SmoothH1
variable (p : Paths Quintic.base)

/-- The abscissa is unchanged and the ordinate is unchanged on [0,1]. -/
private theorem extend (i : Fin 4) : ∃ l : Cycle,
    l.x = p.x i ∧ ∀ t ∈ Icc (0:ℝ) 1, l.y t = p.y i t := by
  let x := p.x i
  let y := p.y i
  have r : RegularLoop Quintic.base.f x y := p.regular i
  let u := Bolza.Geo.vertical ∘ arc Quintic.base x y
  have eq (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : u t = y t := by
    rw [show u t = Bolza.Geo.vertical (arc Quintic.base x y t) from rfl,
      arc_in _ _ _ t ht,Bolza.Geo.vertical_aff (r.onCurve t ht)]
  have lift : ∀ t ∈ Icc (0:ℝ) 1, ∃ f : ℂ → ℂ, Branch f (x t) ∧ u =ᶠ[𝓝 t] f ∘ x := by
    intro t ht
    obtain ⟨a,h,g⟩ := Natural.Lift.sheet (q := Quintic.base) r t ht
    refine ⟨Natural.Lift.root Quintic.base x y t,⟨?_,a.differentiableAt,Eventually.of_forall g⟩,?_⟩
    · rw [h]
      exact r.nonzero t ht
    · filter_upwards [Natural.Lift.same (q := Quintic.base) r t ht] with z hz
      change Bolza.Geo.vertical (arc Quintic.base x y z) = Natural.Lift.root Quintic.base x y t (x z)
      rw [hz,Function.comp_apply,Natural.Lift.chart,Bolza.Geo.vertical_aff (g _)]
  have clf : u 1 = u 0 := by rw [eq 1 (by simp),eq 0 (by simp),r.closedY]
  exact ⟨⟨x,u,r.diff,r.smooth,lift,r.closedX,clf⟩,rfl,eq⟩

def cycles (i : Fin 4) := (extend p i).choose

private theorem monic_period (i : Fin 4) (j : Fin 2) :
    p.period (fun z => z^j.val) i = (cycles p i).period j.val 0 := by
  have e : (cycles p i).x = p.x i ∧ ∀ t ∈ Icc (0:ℝ) 1, (cycles p i).y t = p.y i t :=
    (extend p i).choose_spec
  refine Eq.trans ?_ (congrFun (raw_monic (cycles p) ⟨j.val,by omega⟩) i)
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  simp only [monic,e.1,e.2 t (Ioc_subset_Icc_self ht),mul_div_assoc]

private theorem column (i : Fin 4) (x : Weights) :
    p.columns x i = x 0 * (cycles p i).period 0 0 + x 1 * (cycles p i).period 1 0 := by
  have hf : Quintic.base.FirstKind (fun z => z^(0:Fin 2).val) := base_pow 0
  have hg : Quintic.base.FirstKind (fun z => z^(1:Fin 2).val) := base_pow 1
  have e : (fun z : ℂ => x 0 + x 1*z) =
      x 0 • (fun z : ℂ => z^(0:Fin 2).val) + x 1 • (fun z : ℂ => z^(1:Fin 2).val) := by
    funext z
    simp
  change p.period (fun z => x 0 + x 1*z) i = _
  rw [e,p.period_add (hf.smul _) (hg.smul _),p.period_smul,p.period_smul]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,monic_period]
  rfl

def read : Space →ₗ[ℂ] Ambient := LinearMap.pi fun i => integrate (cycles p i)

def modes (x y : Weights) : closed := ⟨_,unit_harmonic x y⟩

theorem realize (h : p.Pairing) (z : Ambient) :
    ∃ x y, read p (exactForms.mkQ (modes x y)) = z := by
  obtain ⟨x,y,e⟩ := h.decompose z
  refine ⟨x,y,?_⟩
  funext i
  change integrate (cycles p i) (exactForms.mkQ (modes x y)) = z i
  rw [integrate_mk]
  exact (Bolza.Geo.unit_integral x y (cycles p i)).trans (by rw [e,Pi.add_apply,bar,column,column])

theorem read_injective (h : p.Pairing) (bound : BettiBound) :
    Function.Injective (read p) := by
  letI : FiniteDimensional ℂ Space := bound.1
  have onto : Function.Surjective (read p) := by
    intro z
    obtain ⟨x,y,e⟩ := realize p h z
    exact ⟨_,e⟩
  have r := (read p).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top] at r
  have t : Module.finrank ℂ Ambient = 4 := by simp [Ambient]
  have k := bound.2
  have u : Module.finrank ℂ Space = Module.finrank ℂ Ambient := by omega
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank u).mpr onto

end SmoothH1

theorem splitting_of_bound (p : Paths Quintic.base) (h : p.Pairing)
    (bound : SmoothH1.BettiBound) : HodgeSplitting (fun _ => 1) := by
  intro α hα
  let a : closed := ⟨α,hα⟩
  obtain ⟨x,y,e⟩ := SmoothH1.realize p h (SmoothH1.read p (exactForms.mkQ a))
  have eq := SmoothH1.read_injective p h bound e
  have hz : exactForms.mkQ (a - modes x y) = 0 := by rw [map_sub,eq,sub_self]
  obtain ⟨w,hw⟩ := (SmoothH1.zero_iff _).mp hz
  refine ⟨w,x,y,?_⟩
  intro r hr v
  have k : α r v - harmonicForm (fun _ => 1) x y r v = LocalX.D r w v := hw r hr v
  rw [sub_eq_iff_eq_add.mp k]
  simp only [expandForm,harmonicForm,dw,Real.sqrt_one,Complex.ofReal_one,div_one,map_mul,add_assoc]

#print axioms splitting_of_bound
end
end Bolza.Geo
