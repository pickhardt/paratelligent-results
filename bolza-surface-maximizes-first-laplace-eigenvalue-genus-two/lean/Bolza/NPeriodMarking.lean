import NPeriodLoop
import NPeriodPlane

/-! # The forward implication of the period classification

Compare periods in the two supplied homology bases. On the lifted
curve every regular loop is still regular. The pullback of either
elementary differential is a linear combination of the two source
differentials, and testing all integral classes identifies its period
vector. Positivity excludes an antisymplectic action.

Only the converse implication, the Torelli theorem, remains as a
classification input.
-/
namespace Bolza.Geo
open PC PC.MarkedCycles PeriodHodge MeasureTheory Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option maxRecDepth 19000

structure PeriodMarking where
  hom : IntegralHomology
  paths : ∀ p, Paths p
  represent : ∀ (p : Quintic) (w : Lattice), ∃ x y, RegularLoop p.f x y ∧
    hom.read p (p.loop x y) = w
  primitives : Natural.Primitives hom paths
  pairing : PeriodPairing hom
  torelli : ∀ p q : Quintic, p.branch.ncard = 6 → q.branch.ncard = 6 →
    (∃ g : Gauge, g.carries (paths p).plane (paths q).plane) →
      ∃ m : Mobius, m.act '' p.branch = q.branch

namespace IntegralHomology
variable (c : IntegralHomology) (b : ∀ p, Paths p)
    (rep : ∀ (p : Quintic) (w : Lattice), ∃ x y, RegularLoop p.f x y ∧
      c.read p (p.loop x y) = w)
    (pr : Natural.Primitives c b) (h : PeriodPairing c)

variable {m : Mobius} {P Q : Quintic} {s : ℂ} {e : Change}
    (pull : m.Pulls P Q s) (ns : s ≠ 0)
    (act : ∀ l : unitInterval → P.Curve, Continuous l → l 1 = l 0 →
      c.read Q (m.liftMap P Q s ∘ l) = transpose e (c.read P l))

include rep pr pull ns act in
theorem pullback_linear (u v : ℂ) :
    Change.complexify e ((b Q).period (fun z => u+v*z)) =
      (b P).period (fun z => (m.a*m.d-m.b*m.c)/s * (u*m.d+v*m.b) +
        (m.a*m.d-m.b*m.c)/s * (u*m.c+v*m.a) * z) := by
  funext j
  obtain ⟨x,y,r,read⟩ := rep P (Pi.single j 1)
  have cont : Continuous (P.loop x y) := Quintic.Charts.loop_cont P P.canonical r
  have close : P.loop x y 1 = P.loop x y 0 :=
    congrArg P.aff (Prod.ext r.closedX r.closedY)
  suffices ∀ z w : Ambient,
      (∑ i, (c.read P (P.loop x y) i : ℂ) * Change.complexify e z i) =
        (∑ i, (c.read P (P.loop x y) i : ℂ) * w i) →
      Change.complexify e z j = w j by
    apply this
    rw [dual,← act _ cont close,pull.map_loop ns r,
      pr.integrate Q _ (Q.linear_first u v) _ _ (pull.regular_loop ns r),
      pr.integrate P _ (P.linear_first _ _) _ _ r]
    exact setIntegral_congr_fun measurableSet_Ioc fun t ht =>
      pull.integrand ns r u v (Ioc_subset_Icc_self ht)
  intro z w t
  simpa [read,Pi.single_apply] using t

include rep pr h in
theorem branch_carries (m : Mobius) (hm : m.act '' P.branch = Q.branch) :
    ∃ g : Gauge, g.carries (b P).plane (b Q).plane := by
  obtain ⟨t,nt,pt⟩ := m.pull_exists hm
  let charts : P.Charts Q.Curve :=
    ⟨Equiv.ofBijective (m.liftMap P Q t) (pt.bijective nt),pt.aff_cont,pt.inf_cont⟩
  obtain ⟨e',sgn,ac⟩ := c.natural P Q charts.homeo
  have A := h.of_primitives pr P
  have B := h.of_primitives pr Q
  have inc : ∀ z ∈ (b Q).plane, Change.complexify e' z ∈ (b P).plane := by
    intro z hz
    rw [← B.columns_eq] at hz
    obtain ⟨a,rfl⟩ := hz
    change Change.complexify e' ((b Q).period (fun x => a 0 + a 1*x)) ∈ _
    rw [c.pullback_linear b rep pr pt nt (e:=e') ac]
    exact (b P).mem (P.linear_first _ _)
  let g : Gauge := ⟨e',B.oriented A e' inc sgn⟩
  refine ⟨g.inv,fun z => ⟨?_,?_⟩⟩
  · intro hz
    rw [← B.plane_eq A e' inc] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    change Change.complexify g.inv.e (Change.complexify g.e y) ∈ _
    rwa [g.inv_complexify]
  · intro hz
    have h' := inc _ hz
    rwa [show Change.complexify e' (Change.complexify g.inv.e z) = z from
      g.complexify_inv z] at h'

#print axioms pullback_linear
#print axioms branch_carries
end IntegralHomology

def PeriodMarking.basis (a : PeriodMarking) : PeriodBasis where
  hom := a.hom
  paths := a.paths
  represent := a.represent
  primitives := a.primitives
  pairing := a.pairing
  classify p q hp hq := by
    refine ⟨?_,a.torelli p q hp hq⟩
    rintro ⟨m,hm⟩
    exact a.hom.branch_carries a.paths a.represent a.primitives a.pairing m hm

#print axioms PeriodMarking.basis
end
end Bolza.Geo
