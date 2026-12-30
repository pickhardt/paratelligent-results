import SeventeenReach
import SeventeenFree
import SeventeenMidpoint
import SeventeenMinimum
import SeventeenPure
import SeventeenCollision

/-! # A shortest collision is a pure translation

Only one disk needs to map onto the surface. Compactness and local
injectivity give a shortest pair of lifts. After re-centering, the
midpoint of the pair tests the rotational part of the deck map.
This argument requires no classification of the deck group. -/
namespace Bolza.Tube
open Set Metric MeasureTheory PeriodDisk
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000

variable {X : Type} [TopologicalSpace X] {p : X → ℂ → X}

structure Centered (p : X → ℂ → X) : Prop where
  op : Plane.OpenDisks p
  center : ∀ y, p y 0 = y
  move : ChangeCenter p
  onto : ∃ x, ∀ y, ∃ z ∈ unitDisk, p x z = y

namespace Centered
variable (c : Centered p)
include c

theorem pure {x : X} {b : ℂ} (hb : b ∈ unitDisk) (ne : b ≠ 0) (eq : p x b = x)
    (least : ∀ D ∈ displacements p, coshDist 0 b ≤ D) :
    ∃ ℓ : ℝ, Nonempty (Translation (p x) ℓ) ∧ coshDist 0 b = Real.cosh ℓ := by
  obtain ⟨r,hr,h⟩ := c.move x b hb
  rw [eq] at h
  have deck : ∀ z ∈ unitDisk, p x (shift b r z) = p x z := h
  have free := deck_free (c.move.locally_injective c.op x) (shift_cont hb hr) deck
    ⟨b,hb,by rw [shift_zero]; exact ne.symm⟩
  have one : r = 1 := by
    apply midpoint hb ne hr
    intro z hz
    exact least _ ⟨x,z,shift b r z,hz,shift_ball hb hr hz,free z hz,(deck z hz).symm,rfl⟩
  subst r
  exact pure_translation hb ne (by simpa only [one_mul] using h)

variable [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν]

theorem shortest (charts : ∀ x, Disk.Chart ν (p x)) :
    ∃ (x : X) (ℓ : ℝ), Nonempty (Translation (p x) ℓ) ∧
      IsLeast (displacements p) (Real.cosh ℓ) := by
  obtain ⟨o,onto⟩ := c.onto
  obtain ⟨K,hK,sub,rep⟩ := compact_reps (c.move.open_at c.op c.center o) onto
  obtain ⟨_,d⟩ := has_collision charts
  obtain ⟨z,hz,w,hw,ne,eq,_⟩ := c.move.represent o sub rep d
  obtain ⟨u,hu,v,hv,ne',eq',lo⟩ := min_pair (charts o).cont
    (c.move.locally_injective c.op o) K hK sub ⟨z,hz,w,hw,ne,eq⟩
  have least : IsLeast (displacements p) (coshDist u v) := by
    refine ⟨⟨o,u,v,sub hu,hv,ne',eq',rfl⟩,?_⟩
    intro D hD
    obtain ⟨a,ha,b,hb,nn,e,rfl⟩ := c.move.represent o sub rep hD
    exact lo a ha b hb nn e
  obtain ⟨x,b,hb,n,e,h⟩ := c.move.centered least.1
  rw [h] at least
  obtain ⟨ℓ,T,k⟩ := c.pure hb n e (fun _ hD => least.2 hD)
  exact ⟨x,ℓ,T,k ▸ least⟩

theorem realized (charts : ∀ x, Disk.Chart ν (p x)) :
    (∃ x, Nonempty (Translation (p x) (systole p))) ∧
    IsLeast (displacements p) (Real.cosh (systole p)) := by
  obtain ⟨x,ℓ,⟨T⟩,m⟩ := c.shortest charts
  have l : IsLeast (lengths p) ℓ := by
    refine ⟨⟨x,⟨T⟩⟩,?_⟩
    rintro k ⟨y,⟨S⟩⟩
    have h := Real.cosh_le_cosh.mp (m.2 S.axis_mem)
    rwa [abs_of_pos T.pos,abs_of_pos S.pos] at h
  rw [systole,l.csInf_eq]
  exact ⟨⟨x,⟨T⟩⟩,m⟩

#print axioms pure
#print axioms shortest
#print axioms realized
end Centered
end
end Bolza.Tube
