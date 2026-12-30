import MCCut
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # The closed pieces of a cut hyperbolic surface
Use one bounded patch in the covering plane for each piece. Its image
is compact. Connectedness of the base follows from the projection
and the connectedness of the full upper sheet. -/
namespace Klein.Primitive.Lifted
open Pf Pf.Homology Short Set Filter
open scoped Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 27000
open Passage
variable {l : ℕ → ℝ} {a : Cycles l} {c : L} {q : Complement a.v id c}

def graphPt (w : V) : Space := (Real.sqrt (1 + w.1^2 + w.2^2), w)

theorem sheet_connected : IsPreconnected {p : Space | upper p} := by
  have e : graphPt '' Set.univ = {p : Space | upper p} := by
    ext p
    constructor
    · rintro ⟨w,_,rfl⟩
      have k : 0 < 1 + w.1^2 + w.2^2 := by positivity
      refine ⟨?_,Real.sqrt_pos.mpr k⟩
      simp only [graphPt,lor,dot,← sq,Real.sq_sqrt k.le]
      ring
    · intro h
      obtain ⟨r,w⟩ := p
      refine ⟨w,mem_univ _,Prod.ext ?_ rfl⟩
      have t := h.1
      change Real.sqrt (1+w.1^2+w.2^2) = r
      have pos : 0 < r := h.2
      simp only [lor,dot] at t
      rw [show 1+w.1^2+w.2^2=r^2 by linarith, Real.sqrt_sq pos.le]
  rw [← e]
  have d : Continuous graphPt := by unfold graphPt; fun_prop
  exact isPreconnected_univ.image _ d.continuousOn

theorem bank_valid (q : Complement a.v id c) {i : ℕ} (hi : i ∈ c) (b : Bool) :
    banks q i b < q.cells.length := by
  have h : (i,b) ∈ (q.cells.map Region.flags).flatten := by
    apply q.copies.mem_iff.mpr
    cases b
    · exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i,hi,rfl⟩))
    · exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨i,hi,rfl⟩))
  obtain ⟨f,hf,m⟩ := List.mem_flatten.mp h
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hf
  exact List.findIdx_lt_length_of_exists ⟨r,hr,decide_eq_true m⟩

structure CutPlane (a : Cycles l) where
  x : a.Point
  [space : TopologicalSpace a.Point]
  hausdorff : T2Space a.Point
  continuous : ContinuousOn (a.proj x) {p | upper p}
  homology : a.Deck → Coordinates

structure Patches (D : CutPlane a) (q : Complement a.v id c) where
  zone : ℕ → Set Space
  connected : ∀ n < q.cells.length, IsConnected (zone n)
  compact : ∀ n < q.cells.length, IsCompact (closure (zone n))
  sheet : ∀ n < q.cells.length, closure (zone n) ⊆ {p | upper p}
  cover : ∀ y, ∃ n < q.cells.length, y ∈ a.proj D.x '' closure (zone n)
  overlap : ∀ n < q.cells.length, ∀ m < q.cells.length, n ≠ m →
    ∀ y ∈ a.proj D.x '' closure (zone n), y ∈ a.proj D.x '' closure (zone m) →
      ∃ i ∈ c, ∃ b, n = banks q i b ∧ m = banks q i (!b) ∧ ∃ t, y = a.path i t

namespace Patches
variable {D : CutPlane a} (P : Patches D q)
def cell (n : ℕ) : Set a.Point := a.proj D.x '' closure (P.zone n)

theorem closed (n : ℕ) (hn : n < q.cells.length) :
    letI := D.space
    IsClosed (P.cell n) := by
  letI := D.space
  letI := D.hausdorff
  exact ((P.compact n hn).image_of_continuousOn (D.continuous.mono (P.sheet n hn))).isClosed

include P in
theorem full :
    letI := D.space
    IsPreconnected (univ : Set a.Point) := by
  letI := D.space
  have e : a.proj D.x '' {p | upper p} = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨n,hn,z,hz,rfl⟩ := P.cover y
    exact ⟨z,P.sheet n hn hz,rfl⟩
  rw [←e]
  exact sheet_connected.image _ D.continuous

#print axioms sheet_connected
#print axioms bank_valid
#print axioms full
end Patches
end
end Klein.Primitive.Lifted
