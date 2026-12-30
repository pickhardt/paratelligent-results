import NineteenActionOrbit

/-! # Symmetries from a table of 96 triangles

A permutation of tiles preserves area if it commutes with the charts
almost everywhere. One representative word for each tile suffices.
The only representation check needed on the table is left multiplication
of a word by a generator. No choice of word at a seam is needed.
-/
namespace Bolza.Quasi.Mirrors
open MeasureTheory Lens
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000
attribute [local instance] Model.meas Model.finite Model.normed Model.ips
variable {m : Model} {d : ℕ} {P Q : ℝ} {g : TriangleCover m P Q}

def index (perm : Fin 3 → Equiv.Perm (Fin 96)) : List (Fin 3) → Fin 96
  | [] => 0
  | i::w => perm i (index perm w)

structure Table (g : TriangleCover m P Q) where
  gen : Fin 3 → m.X ≃ᵐ m.X
  perm : Fin 3 → Equiv.Perm (Fin 96)
  step : ∀ i k, ∀ᵐ z ∂Triangle.area P Q, gen i (g.chart k z) = g.chart (perm i k) z
  word : Fin 96 → List (Fin 3)
  reaches : ∀ k, index perm (word k) = k

namespace Table
variable (a : Table g)

private theorem split (g : TriangleCover m P Q) (s : Set m.X) (hs : MeasurableSet s) :
    m.μ s = ∑ k, (m.μ.restrict (g.tile k)) s := by
  have f : m.μ = Measure.sum (fun k => m.μ.restrict (g.tile k)) := by
    rw [← Measure.restrict_iUnion_ae g.overlap g.measurable,Measure.restrict_congr_set g.cover,
      Measure.restrict_univ]
  exact (congrArg (fun μ : Measure m.X => μ s) f).trans
    ((Measure.sum_apply _ hs).trans (tsum_fintype _))

theorem preserves (i : Fin 3) : MeasurePreserving (a.gen i) m.μ m.μ := by
  refine ⟨(a.gen i).measurable,Measure.ext fun s hs => ?_⟩
  have f (k : Fin 96) : (m.μ.restrict (g.tile k)).map (a.gen i) =
      m.μ.restrict (g.tile (a.perm i k)) := by
    rw [← (g.maps k).map_eq,← (g.maps (a.perm i k)).map_eq,
      Measure.map_map (a.gen i).measurable (g.maps k).measurable]
    exact Measure.map_congr (a.step i k)
  rw [Measure.map_apply (a.gen i).measurable hs,split g _ ((a.gen i).measurable hs),split g s hs]
  refine Eq.trans ?_ (Equiv.sum_comp (a.perm i) (fun k => (m.μ.restrict (g.tile k)) s))
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Measure.map_apply (a.gen i).measurable hs, f]

def frame : Frame m.μ := ⟨a.gen,a.preserves⟩

theorem location (w : List (Fin 3)) :
    ∀ᵐ z ∂Triangle.area P Q, a.frame.act w (g.chart 0 z) = g.chart (index a.perm w) z := by
  induction w with
  | nil => exact Filter.Eventually.of_forall fun _ => rfl
  | cons i w ih =>
    filter_upwards [ih,a.step i (index a.perm w)] with z hz h
    rw [Frame.act,hz]
    exact h

theorem words : Words g.tiles a.frame := by
  refine ⟨a.word,?_⟩
  apply g.valid.lift_ae (f := fun z =>
    ∀ k, g.chart k z = a.frame.act (a.word k) (g.chart 0 z))
  apply ae_all_iff.mpr
  intro k
  filter_upwards [a.location (a.word k)] with z hz
  rw [hz,a.reaches]

def Compatible (M : Mat d) : Prop :=
  ∀ i k v, transform M (a.word (a.perm i k)) v = M i (transform M (a.word k) v)

def OnTiles (p : Fin d → Lp ℝ 2 m.μ) (M : Mat d) : Prop :=
  ∀ k, ∀ᵐ z ∂Triangle.area P Q, ∀ j,
    p j (g.chart k z) = transform M (a.word k) (fun l => p l (g.chart 0 z)) j

theorem law {p : Fin d → Lp ℝ 2 m.μ} {M : Mat d}
    (meas : ∀ i, Measurable (M i)) (comp : a.Compatible M) (t : a.OnTiles p M) :
    Law a.frame p M := by
  intro i
  apply ae_all_iff.mpr
  intro j
  have mp (k : Fin d) : Measurable (p k) := (Lp.stronglyMeasurable (p k)).measurable
  have mset : MeasurableSet {z | p j (a.frame.g i z) = M i (fun k => p k z) j} :=
    measurableSet_eq_fun ((mp j).comp (a.gen i).measurable)
      ((measurable_pi_apply j).comp ((meas i).comp (measurable_pi_lambda _ mp)))
  suffices h : ∀ᵐ z ∂m.μ.restrict Set.univ, p j (a.frame.g i z) = M i (fun k => p k z) j by
    rwa [Measure.restrict_univ] at h
  apply (ae_restrict_congr_set g.cover).mp
  apply (ae_restrict_iUnion_iff g.tile _).mpr
  intro k
  rw [← (g.maps k).map_eq, ae_map_iff (g.maps k).measurable.aemeasurable mset]
  filter_upwards [a.step i k,t k,t (a.perm i k)] with z s r v
  change p j (a.gen i (g.chart k z)) = _
  rw [s,v j,comp]
  exact congrArg (fun y => M i y j) (funext r).symm

#print axioms frame
#print axioms law
#print axioms words
end Table
end
end Bolza.Quasi.Mirrors
