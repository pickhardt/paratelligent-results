import KleinTensors

/-! # Harmonic tangent fields as quadrics in the canonical differentials
The two real blocks of the seed give a linear map into the full
harmonic space. Coordinates in the real monomial basis then recover
all of the complex coefficients, simultaneously for every chamber. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
open MeasureTheory Finset ComplexTest
open Symmetry.Canonical ComplexColumn
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 36000
set_option synthInstance.maxHeartbeats 160000
open Hurwitz DeckFrame Broken

variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {m : Measure S} [IsFiniteMeasure m]
  {ν' : Measure B} [IsFiniteMeasure ν'] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ} {a : Triangulation H m ν' g}

def basePoly (u : UpperUniformization) (c : Fin 6 → ℂ) (z : ℂ) : ℂ :=
  ∑ j, c j * productAt (canonical (u.data.edge.disk.F z) (Symmetry.Canonical.velocity u.data.edge.disk.F z)) j

def seedLinear (d : Seed a) : Parts →ₗ[ℝ] harmonicSpace d.disks where
  toFun z := ⟨d.field z,d.continuous_field z,fun x =>
    ⟨fun t => d.gp.poly z.1 x t + d.gm.poly z.2 x t,
     (d.gp.analytic z.1 x).add (d.gm.analytic z.2 x),by
       intro t ht
       rw [Seed.field,Trivialization.read_add,d.gp.expand _ _ _ ht,d.gm.expand _ _ _ ht,mul_add]⟩⟩
  map_add' y z := by
    apply Subtype.ext
    funext x
    change d.field (y+z) x = d.field y x + d.field z x
    simp only [Seed.field,synth,Prod.fst_add,Prod.snd_add,Pi.add_apply,add_smul,sum_add_distrib]
    abel
  map_smul' c z := by
    apply Subtype.ext
    funext x
    change d.field (c • z) x = c • d.field z x
    simp only [Seed.field,synth,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_add,
      Finset.smul_sum,smul_eq_mul,mul_smul]

def pairCoords : (QuadIndex → ℝ) →ₗ[ℝ] (Fin 6 → ℂ) where
  toFun := OneForms.pack
  map_add' y z := by
    funext j
    simp only [OneForms.pack,Pi.add_apply,Complex.ofReal_add]
    ring
  map_smul' c z := by
    funext j
    change OneForms.pack (c • z) j = c • OneForms.pack z j
    simp only [OneForms.pack,Pi.smul_apply,smul_eq_mul,Complex.ofReal_mul,Complex.real_smul]
    ring

omit [IsFiniteMeasure m] in
theorem quad_coords {d : Trivialization m} (b : OneForms d) (cover : Covers b.v)
    [FiniteDimensional ℝ (harmonicSpace d)] (rank : Module.finrank ℝ (harmonicSpace d) ≤ 12)
    (A : Parts →ₗ[ℝ] harmonicSpace d) :
    ∃ C : Parts →ₗ[ℝ] (Fin 6 → ℂ), ∀ y x, (A y).val x = bel (d.orientation x)
      (∑ j, C y j * productAt (b.v x) j) := by
  let e := b.basis cover rank
  refine ⟨pairCoords.comp (e.equivFun.toLinearMap.comp A),fun y x => ?_⟩
  have k : b.combine (e.equivFun (A y)) = A y := by
    simp only [OneForms.combine,← b.basis_eq cover rank]
    exact e.sum_equivFun (A y)
  exact (congrArg (fun v : harmonicSpace d => v.val x) k.symm).trans
    (b.value (e.equivFun (A y)) x)

theorem plane_coords [CompactSpace S] (p : Plane a) :
    ∃ C : Parts →ₗ[ℝ] (Fin 6 → ℂ), ∀ y x, p.generator.seed.field y x =
      bel (a.light x) (∑ j, C y j * productAt (p.quartic.forms.v x) j) := by
  have e := CyclicCover.dimension p.quartic p.seams
  letI := e.1
  obtain ⟨C,h⟩ := quad_coords p.quartic.forms p.quartic.covers e.2 (seedLinear p.generator.seed)
  refine ⟨C,fun y x => ?_⟩
  rw [← p.sign]
  exact h y x

#print axioms plane_coords
end
end Klein.Stability.Tiles.Triangulation.Standard.MirrorCut
