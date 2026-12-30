import RIncrement
import RDimension

/-! # Four side increments bound the dimension of smooth cohomology

The primitive need not be chosen linearly. Its side increments do
depend linearly on the form, because changing a primitive adds a
constant. A form whose four increments vanish has a global potential.
-/
namespace Bolza.Geo
open Quintic PeriodSym.Curve GeoProducts Metric Quasi.Mirrors.Oct SmoothH1
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 18000

def increments (G : ℂ → ℂ) (j : Fin 4) : ℂ :=
  G (pairing (j.castLE (by decide : 4 ≤ 8)) 0) - G 0

theorem UniformDisk.Pulls.same {b : UniformDisk base} {x : base.Curve}
    {α : TangentForm} {F G : ℂ → ℂ} (f : b.Pulls x α F) (g : b.Pulls x α G)
    (o : Crossing.OrdinaryProjection base b.cover) : increments F = increments G := by
  funext j
  let i := j.castLE (by decide : 4 ≤ 8)
  have hz : (0:ℂ) ∈ ball (0:ℂ) 1 := mem_ball_self one_pos
  have k := disk_constant (fun z => F z - G z) (f.local_diff g o) (pairing_mem i hz) hz
  change F (pairing i 0) - G (pairing i 0) = F 0 - G 0 at k
  change F (pairing i 0) - F 0 = G (pairing i 0) - G 0
  linear_combination k

theorem UniformDisk.betti (b : UniformDisk base)
    (o : Crossing.OrdinaryProjection base b.cover) (x : base.Curve)
    (s : Presentation (b.cover x)) : BettiBound := by
  choose G hG using fun a : closed => b.develop x o a.val a.property
  apply of_detectors (fun a => increments (G a))
  · intro a c
    have h : b.Pulls x (a+c).val (G a + G c) := (hG a).add (hG c)
    rw [(hG (a+c)).same h o]
    funext j
    simp only [increments,Pi.add_apply]
    abel
  · intro r a
    have h : b.Pulls x (r • a).val (r • G a) := (hG a).scale r
    rw [(hG (r • a)).same h o]
    funext j
    simp only [increments,Pi.smul_apply,smul_sub]
  · intro a vanish
    have fiber := deck_four s (G a)
      (fun j => ((hG a).precompose o s j).local_diff (hG a) o)
      (fun i => sub_eq_zero.mp (congrFun vanish i))
    exact b.descend o x a.val (G a) (hG a).smooth (hG a).read fiber

#print axioms UniformDisk.betti
end
end Bolza.Geo
