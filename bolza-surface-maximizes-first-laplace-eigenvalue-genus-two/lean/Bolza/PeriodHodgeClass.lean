import PeriodHodge
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases

/-! The two solutions are closed forms of the deformed type. Their classes
in the original holomorphic and antiholomorphic bases are the two graph
columns. Both planes have dimension two over ℂ. -/
namespace Bolza.PeriodHodge
noncomputable section
set_option maxHeartbeats 2200000
abbrev Pair := Fin 2 → ℂ
abbrev Cohom := Pair × Pair
abbrev Plane := Submodule ℂ Cohom

variable {H U V Y W : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [AddCommGroup W] [Module ℝ W]
    (d : PeriodHodge H U V Y W)

def periodColumn (y : Y) (i : Fin 2) : Cohom :=
  (Pi.single i 1, fun j => d.cup (d.eta j) (d.col i y))

def periodPlane (y : Y) : Plane :=
  Submodule.span ℂ (Set.range (d.periodColumn y))

theorem independent (y : Y) : LinearIndependent ℂ (d.periodColumn y) :=
  LinearIndependent.of_comp (LinearMap.fst ℂ Pair Pair) (Pi.linearIndependent_single_one (Fin 2) ℂ)

theorem plane_rank (y : Y) : Module.finrank ℂ (d.periodPlane y) = 2 :=
  (finrank_span_eq_card (d.independent y)).trans (Fintype.card_fin _)

theorem mem_plane_iff (y : Y) (z : Cohom) :
    z ∈ d.periodPlane y ↔ ∀ j, z.2 j =
      z.1 0 * d.cup (d.eta j) (d.col 0 y) + z.1 1 * d.cup (d.eta j) (d.col 1 y) := by
  constructor
  · intro hz
    unfold periodPlane at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      fin_cases i <;> simp [periodColumn,Pi.single_apply]
    | zero => simp
    | add a b _ _ ha hb =>
      intro j
      change a.2 j + b.2 j = (a.1 0 + b.1 0) * _ + (a.1 1 + b.1 1) * _
      rw [ha j,hb j]
      ring
    | smul r a _ ha =>
      intro j
      change r * a.2 j = (r * a.1 0) * _ + (r * a.1 1) * _
      rw [ha j]
      ring
  · intro h
    have mem (i : Fin 2) : d.periodColumn y i ∈ d.periodPlane y :=
      Submodule.subset_span ⟨i,rfl⟩
    have e : z = z.1 0 • d.periodColumn y 0 + z.1 1 • d.periodColumn y 1 := by
      refine Prod.ext ?_ ?_
      · funext i
        fin_cases i <;> simp [periodColumn,Pi.single_apply]
      · funext j
        exact h j
    exact e.symm ▸ (d.periodPlane y).add_mem ((d.periodPlane y).smul_mem _ (mem 0))
      ((d.periodPlane y).smul_mem _ (mem 1))

def form (h : H) (i : Fin 2) : U × V := (d.alpha h i, d.M h (d.alpha h i))

/-- The exact correction leaving the old harmonic representative. -/
theorem exact_difference [CompleteSpace U] (disk : d.Disk) {h : H} (hh : ‖h‖ ≤ 0.033)
    (i : Fin 2) : ∃ w : W, d.form h i =
    (d.eta i,d.col i (d.F h)) + (d.del w,d.bar w) ∧ d.col i (d.F h) ∈ d.K := by
  refine ⟨d.potential (d.M h (d.alpha h i)),?_,?_⟩
  · refine Prod.ext (d.equation disk hh i) ?_
    change d.M h (d.alpha h i) = d.col i (d.F h) + d.bar _
    rw [d.graph disk h hh i _ (d.equation disk hh i),add_comm]
    exact (d.decompose _).symm
  · rw [d.graph disk h hh i _ (d.equation disk hh i)]
    exact d.mem _

/-- S is the space of curves with an integral symplectic marking, X the
space of isomorphism classes. All cohomology coordinates use the common
marking, expressed in the fixed complex Hodge basis. The relation 'rep'
associates closed representatives with their classes. 'regular' is the
weak holomorphic regularity input and 'torelli' is the marked form of
global Torelli. Nothing here assumes which plane a deformation realizes. -/
structure Marking (S X : Type) where
  forget : S → X
  periods : S → Plane
  deform : H → S
  rank : ∀ s, Module.finrank ℂ (periods s) = 2
  rep : (U × V) → Cohom → Prop
  harmonic : ∀ (i : Fin 2) (v : V), v ∈ d.K →
    rep (d.eta i,v) (Pi.single i 1, fun j => d.cup (d.eta j) v)
  exactForm : ∀ a c, rep a c → ∀ w, rep (a + (d.del w,d.bar w)) c
  regular : ∀ h, ‖h‖ ≤ 0.033 → ∀ x c, rep (x,d.M h x) c → c ∈ periods (deform h)
  torelli : ∀ s t, periods s = periods t → forget s = forget t

namespace Marking
variable {d} {S X : Type} (m : Marking d S X) [CompleteSpace U]

theorem class_of_form (disk : d.Disk) {h : H} (hh : ‖h‖ ≤ 0.033) (i : Fin 2) :
    m.rep (d.form h i) (d.periodColumn (d.F h) i) := by
  obtain ⟨w,e,hk⟩ := d.exact_difference disk hh i
  rw [e]
  exact m.exactForm _ _ (m.harmonic i _ hk) w

theorem realized (disk : d.Disk) {h : H} (hh : ‖h‖ ≤ 0.033) :
    m.periods (m.deform h) = d.periodPlane (d.F h) := by
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact m.regular h hh (d.alpha h i) _ (m.class_of_form disk hh i)
  · rw [m.rank,d.plane_rank]

theorem tore (disk : d.Disk) (s : S) (Z : Y) (target : m.periods s = d.periodPlane Z)
    {h : H} (hh : ‖h‖ < 0.033) (eq : d.F h = Z) :
    m.forget (m.deform h) = m.forget s := by
  apply m.torelli
  rw [m.realized disk hh.le,eq,target]

#print axioms mem_plane_iff
#print axioms realized
#print axioms tore
end Marking
end
end Bolza.PeriodHodge
