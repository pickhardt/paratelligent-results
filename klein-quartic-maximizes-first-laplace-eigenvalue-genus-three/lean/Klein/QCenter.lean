import QDisks
/-! The intrinsic differential in a centered disk. The scale is the
derivative of the disk automorphism. Its square is the prescribed
transition for a quadratic differential. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory Finset ComplexTest
open Symmetry.Canonical ComplexColumn
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2550000
set_option maxRecDepth 26000
variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S}
  {ν : Measure B} {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ}
  {d : Trivialization μ}

open _root_.Metric
namespace Disks
variable (b : Disks d)
def formsAt (x : S) := canonical (b.p x) (b.v x)

theorem continuous_forms (i : Fin 3) : Continuous (fun x => b.formsAt x i) := by
  have h : Continuous (fun x => canonical (b.P x 0) (velocity (b.P x) 0) i) :=
    canonical_cont (p:=fun x => b.P x 0) (v:=fun x => velocity (b.P x) 0)
      b.point b.tangent (fun x => b.jet x origin) i
  have c : Continuous (fun e : Bool =>
      (direct e).toContinuousLinearEquiv.toContinuousLinearMap) := continuous_of_discreteTopology
  have eq (x : S) : b.formsAt x =
      orientTriple (d.orientation x) (canonical (b.P x 0) (velocity (b.P x) 0)) := by
    simpa only [formsAt,p,facePath,Complex.ofReal_zero,v] using
      turned_value (b.jet x origin) (d.orientation x)
  simp_rw [eq]
  exact (c.comp b.orientation).clm_apply h

theorem change (x : S) (z : ℂ) (hz : ‖z‖ < 1) :
    orientTriple (d.orientation x) (b.formsAt (d.pt x z)) =
    scaleAt z (b.turn x z) • canonical (b.P x z) (velocity (b.P x) z) := by
  let y := d.pt x z
  have m : z ∈ ball (0:ℂ) 1 := by simpa only [mem_ball,dist_zero_right]
  have j := b.jet x m
  have o : diskChange z (b.turn x z) 0 = z := by simp [diskChange]
  have l := along_curve (p := b.P x) (fun i =>
    (b.hol x i).differentiableAt (isOpen_ball.mem_nhds m)) o (change_center z (b.turn x z))
  obtain ⟨r,t,hr,hp,hv⟩ := ((b.direction y).orient (d.orientation x)).related
    l (by rw [o]; exact j.ne) (b.transition x z hz)
  change orientTriple (d.orientation x) (b.p y) = r • b.P x (diskChange z (b.turn x z) 0) at hp
  rw [o] at hp
  rw [o,smul_smul] at hv
  change orientTriple (d.orientation x) (canonical (b.p y) (b.v y)) = _
  rw [← turned_value (b.frame y),hp,hv]
  exact j.scale hr _ _

def forms : OneForms d where
  v := b.formsAt
  continuous := b.continuous_forms
  orientation := b.orientation
  localForm x i z := canonical (b.P x z) (velocity (b.P x) z) i
  holo x := lift_holo isOpen_ball (b.hol x) (b.nonzero x) (b.equation x) (b.immersed x)
  scale x z := scaleAt z (b.turn x z)
  square x z hz := by
    simp only [scaleAt,Trivialization.factor,mul_pow,b.phase x z hz,Complex.ofReal_pow,
      Complex.ofReal_sub,Complex.ofReal_one]
  change x z hz i := congrFun (b.change x z hz) i

theorem covers : Covers b.forms.v := by
  intro q hn he
  obtain ⟨x,r,hr,hx⟩ := b.onto q hn he
  change b.p x = r • q at hx
  refine ⟨x,_,mul_ne_zero (b.frame x).nonzero hr,?_⟩
  change residue (b.p x) (b.v x) • b.p x = _
  rw [← smul_smul,hx]
#print axioms forms
#print axioms covers
end Disks
end
end Klein.Stability.Tiles.Triangulation
