import APlaneCut
import Mathlib.Topology.Connected.LocallyConnected

/-! # Recovering the quotient topology
The finitely many closed lifted patches give a compact surjective
restriction of the continuous projection. Since the base is Hausdorff,
the full projection is a quotient map. -/
namespace Klein.Pants.Weave.Paving
open Primitive Primitive.Lifted Set Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 34000

theorem graph_high (x : V) : upper (graphPt x) := by
  have p : 0 < 1+x.1^2+x.2^2 := by positivity
  refine ⟨?_,Real.sqrt_pos.mpr p⟩
  simp only [graphPt,lor,dot,← sq,Real.sq_sqrt p.le]
  ring

theorem graph_back {p : Space} (h : upper p) : graphPt p.2 = p := by
  obtain ⟨s,v⟩ := p
  refine Prod.ext ?_ rfl
  have k := h.1
  have pos : 0 < s := h.2
  simp only [lor,dot] at k
  change Real.sqrt (1+v.1^2+v.2^2) = s
  rw [show 1+v.1^2+v.2^2=s^2 by linarith,Real.sqrt_sq pos.le]

theorem compact_quotient {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f : X → Y} (hf : Continuous f) {K : Set X} (compact : IsCompact K)
    (onto : ∀ y, ∃ x ∈ K, f x = y) : IsQuotientMap f := by
  have su : Function.Surjective f := fun y => by obtain ⟨x,_,e⟩ := onto y; exact ⟨x,e⟩
  have pull (U : Set Y) (h : IsClosed (f ⁻¹' U)) : IsClosed U := by
    have e : U = f '' (K ∩ f ⁻¹' U) := by
      ext y
      constructor
      · intro hy
        obtain ⟨x,q,rfl⟩ := onto y
        exact ⟨x,⟨q,hy⟩,rfl⟩
      · rintro ⟨x,⟨_,q⟩,rfl⟩
        exact q
    rw [e]
    exact ((compact.inter_right h).image hf).isClosed
  exact isQuotientMap_iff_isClosed.mpr ⟨su,fun U => ⟨fun h => h.preimage hf,pull U⟩⟩

namespace TopologyOn
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
    {a : Anchored D} (T : TopologyOn a) {lam : ℝ} {W : Weak lam C.Point}
    {A : Spline.Area W} (b : Banks T A [])

def projection (_ : TopologyOn a) (x : V) := C.proj a.origin (graphPt x)

theorem cont : letI := T.space; Continuous T.projection := by
  letI := T.space
  have e : Continuous graphPt := by unfold graphPt; fun_prop
  exact T.continuous.comp_continuous e graph_high

include b in
theorem quotient : letI := T.space; IsQuotientMap T.projection := by
  letI := T.space
  letI := T.hausdorff
  let K := ⋃ i ∈ Iio b.parts.cells.length, closure (b.patches.zone i)
  have compact : IsCompact K :=
    (finite_Iio _).isCompact_biUnion fun i hi => b.patches.compact i hi
  apply compact_quotient T.cont (compact.image continuous_snd)
  intro y
  obtain ⟨n,hn,p,hp,rfl⟩ := b.patches.cover y
  refine ⟨p.2,⟨p,mem_iUnion₂.mpr ⟨n,hn,hp⟩,rfl⟩,?_⟩
  unfold projection
  rw [graph_back (b.patches.sheet n hn hp)]
  rfl

#print axioms quotient
end TopologyOn
end
end Klein.Pants.Weave.Paving
