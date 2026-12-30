import WModeNorm

/-! # First-eigenfunction trials in the original area measure

Linearity of the two-jet identifies the slope with the actual
derivative. On the deformed surface only the new gradient and its
regularity and integrability are needed to form a Rayleigh test. -/
namespace Bolza.Quasi.Surface
open MeasureTheory Metric Filter Topology Moment Deformation
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 20000

variable {X : Type} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {p : X → ℂ → X}
    {charts : ∀ x, Disk.Chart ν (p x)} {q : Realization ν p charts}
    {b : MirrorGerm p q.orbit.mirrors}
open Lens

section
variable (q : Realization ν p charts) (c : Tube.Centered p)
    (b : MirrorGerm p q.orbit.mirrors) (u : First.V)

theorem trial_jet (x : X) :
    AtJet (chart p (trialValue q c b u) x)
      ⟨chart p (trialValue q c b u) x 0,trialSlope q c b u x,
        q.res.lam 0 * trialValue q c b u x⟩ := by
  have e (i : Fin 3) :
      AtJet (fun z => u i * chart p (q.firstRep c b.iso i) x z)
        ⟨u i * chart p (q.firstRep c b.iso i) x 0,
          u i • grad p (q.firstRep c b.iso i) x,
          q.res.lam 0 * (u i * q.firstRep c b.iso i x)⟩ := by
    have g := chartRules.mul (AtJet.constant (u i))
      (AtJet.ofSmooth (q.firstRep_smooth c b.iso i x))
    simp only [Jet.mul,smul_zero,add_zero,mul_zero,inner_zero_left,sub_zero] at g
    have d : (chartJet (chart p (q.firstRep c b.iso i) x)).l =
        q.res.lam 0 * q.firstRep c b.iso i x := q.firstRep_lap c b.iso i x
    rw [d,mul_left_comm (u i) (q.res.lam 0)] at g
    exact g
  have r := chartRules.add (chartRules.add (e 0) (e 1)) (e 2)
  unfold chart
  simp only [trialValue,trialSlope,Fin.sum_univ_three,mul_add]
  exact r

theorem trial_c2 : C2 p (trialValue q c b u) := fun x => (trial_jet q c b u x).1

theorem trial_grad : grad p (trialValue q c b u) = trialSlope q c b u :=
  funext fun x => congrArg Jet.g (trial_jet q c b u x).2

theorem trial_lap (x : X) : lap p (trialValue q c b u) x = q.res.lam 0 * trialValue q c b u x :=
  congrArg Jet.l (trial_jet q c b u x).2

theorem trial_reg : Tube.COne (Tube.scaled p) (trialValue q c b u) (trialSlope q c b u) := by
  rw [← trial_grad q c b u]
  exact (trial_c2 q c b u).cOne

theorem trial_continuous : Continuous (trialValue q c b u) :=
  (q.res.calculus.intrinsic _ (trial_c2 q c b u)).1

theorem trial_dir_continuous : Continuous (fun x => ‖trialSlope q c b u x‖^2) := by
  rw [← trial_grad q c b u]
  exact (q.res.calculus.intrinsic _ (trial_c2 q c b u)).2.1

variable {τ : Measure X} [IsFiniteMeasure τ] {P : X → ℂ → X}

def trialTest (g : X → ℂ)
    (reg : Tube.COne (Tube.scaled P) (trialValue q c b u) g)
    (dir : Integrable (fun x => ‖g x‖^2) τ) : Test (area ν) τ P where
  f := trialValue q c b u
  g := g
  reg := reg
  orig := continuous_int (trial_continuous q c b u)
  orig₂ := continuous_int ((trial_continuous q c b u).pow 2)
  mean_zero := trial_mean q c b u
  int := continuous_int (trial_continuous q c b u)
  int₂ := continuous_int ((trial_continuous q c b u).pow 2)
  dir := dir

theorem trialTest_N (l : SixDisks q) (hu : First.sq u = 1)
    (g : X → ℂ) (reg : Tube.COne (Tube.scaled P) (trialValue q c b u) g)
    (dir : Integrable (fun x => ‖g x‖^2) τ) :
    (trialTest q c b u g reg dir).N = 1 :=
  trial_mass q c l b u hu

#print axioms trial_jet
#print axioms trial_reg
#print axioms trialTest
#print axioms trialTest_N
end
end
end Bolza.Quasi.Surface
