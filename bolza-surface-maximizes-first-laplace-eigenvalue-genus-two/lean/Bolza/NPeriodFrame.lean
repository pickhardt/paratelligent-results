import NPeriodAdd
import NPeriodSeparate
import NPeriodMarking

/-! # Realizing arbitrary integral coordinates by regular loops

The four paths defining the period matrix are enough. The periods of
single regular loops form an additive subgroup containing the four
columns. Positivity then identifies the integral class of the loop
realizing any prescribed linear combination.
-/
namespace Bolza.Geo
open PC PC.MarkedCycles PeriodHodge MeasureTheory Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 18000

namespace Paths
variable {P : Quintic} (p : Paths P)

def evaluation (w : Lattice) (a b : ℂ) :=
  ∑ i, (w i : ℂ) * p.period (fun z => a+b*z) i

theorem unit_can (j : Fin 4) : PeriodWalk.Can P (p.evaluation (Pi.single j 1)) := by
  refine ⟨PeriodWalk.loop (p.regular j),(p.regular j).closedX,(p.regular j).closedY,?_⟩
  intro a b
  simp only [PeriodWalk.period,intervalIntegral.integral_of_le zero_le_one,PeriodWalk.weight,
    PeriodWalk.loop,evaluation,Paths.period]
  simp [Pi.single_apply]

def realizable : AddSubgroup Lattice where
  carrier := {w | PeriodWalk.Can P (p.evaluation w)}
  zero_mem' := by
    have e : p.evaluation 0 =
        p.evaluation (Pi.single 0 1) + -p.evaluation (Pi.single 0 1) := by
      funext a b
      simp [evaluation]
    change PeriodWalk.Can P (p.evaluation 0)
    rw [e]
    exact (p.unit_can _).add (p.unit_can _).neg
  add_mem' := by
    intro u v h k
    change PeriodWalk.Can P (p.evaluation (u + v))
    rw [show p.evaluation (u + v) = p.evaluation u + p.evaluation v by
      funext a b
      simp [evaluation,add_mul,Finset.sum_add_distrib]]
    exact PeriodWalk.Can.add h k
  neg_mem' := by
    intro u h
    change PeriodWalk.Can P (p.evaluation (-u))
    rw [show p.evaluation (-u) = -p.evaluation u by
      funext a b
      simp [evaluation,Finset.sum_neg_distrib]]
    exact PeriodWalk.Can.neg h

theorem all_can (w : Lattice) : PeriodWalk.Can P (p.evaluation w) := by
  change w ∈ p.realizable
  have e : (∑ j, w j • (Pi.single j 1 : Lattice)) = w := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← e]
  exact p.realizable.sum_mem fun j _ => p.realizable.zsmul_mem (p.unit_can j) _

#print axioms all_can
end Paths

theorem IntegralHomology.realize (h : IntegralHomology) (paths : ∀ p, Paths p)
    (pr : Natural.Primitives h paths) (pair : PeriodPairing h)
    (p : Quintic) (w : Lattice) :
    ∃ x y, RegularLoop p.f x y ∧ h.read p (p.loop x y) = w := by
  obtain ⟨r,hx,hy,e⟩ := (paths p).all_can w
  have closed := r.closed hx hy
  refine ⟨r.x,r.y,closed,(pair.of_primitives pr p).integral_separate _ _ ?_⟩
  intro a b
  dsimp only
  rw [pr.integrate p _ (p.linear_first a b) _ _ closed]
  simpa only [PeriodWalk.period,intervalIntegral.integral_of_le zero_le_one,
    PeriodWalk.weight,Paths.evaluation] using e a b

structure PeriodFrame where
  hom : IntegralHomology
  paths : ∀ p, Paths p
  primitives : Natural.Primitives hom paths
  pairing : PeriodPairing hom
  torelli : ∀ p q : Quintic, p.branch.ncard = 6 → q.branch.ncard = 6 →
    (∃ g : Gauge, g.carries (paths p).plane (paths q).plane) →
      ∃ m : Mobius, m.act '' p.branch = q.branch

def PeriodFrame.marking (a : PeriodFrame) : PeriodMarking where
  hom := a.hom
  paths := a.paths
  represent := a.hom.realize a.paths a.primitives a.pairing
  primitives := a.primitives
  pairing := a.pairing
  torelli := a.torelli

def PeriodFrame.basis (a : PeriodFrame) := a.marking.basis

#print axioms IntegralHomology.realize
#print axioms PeriodFrame.basis
end
end Bolza.Geo
