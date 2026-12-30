import NTReflect
/-! The physical derivatives are read in an oriented frame, reversing
the normal on negative tiles. Smooth global eigenfunctions are scalar
functions on the surface in each of the eight coordinates. Their
pullbacks agree through the reflection, including at vertices. -/
namespace Klein.Stability
open MeasureTheory Real Finset Filter Topology Column Tiles Tiles.Atlas
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

namespace Glass
open Gallery
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {S B : Type} [MeasurableSpace S] [MeasurableSpace B] {μ : Measure S} {ν : Measure B}
  [IsFiniteMeasure μ] [IsFiniteMeasure ν] {c : Calculus H} {g : ℝ} {model : Model μ ν c g}

def wallAt (b : ℕ) : Wall := ⟨(tile b).1 % 3, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 30000000 in
private theorem check : ∀ b : Fin 36,
    (tile b).1 < 3 ∧
    index (tile b).2 < 336 ∧ rep (index (tile b).2) = (tile b).2 ∧
    ((tile b).2.times (side (tile b).1)).sign = ! (tile b).2.sign := by decide +kernel

theorem valid (b : ℕ) (hb : b ∈ range 36) :
    (wallAt b).val = (tile b).1 ∧ (tile b).2 ∈ Column.group ∧
    ((tile b).2.times (side (tile b).1)).sign = ! (tile b).2.sign := by
  obtain ⟨u,v,e,h⟩ := check ⟨b,mem_range.mp hb⟩
  exact ⟨Nat.mod_eq_of_lt u,e ▸ member ⟨_,v⟩,h⟩

abbrev Lifts (H : Type) := H → Column.G → ℂ → Fin 8 → ℂ
def sign (b : ℕ) (n : Bool) := if n then orient (tile b).2 else 1

def observe (U : Lifts H) (w : H) : Readout := fun b n i y =>
  sign b n * deriv ((fun z => U w (tile b).2 z ⟨i%8, Nat.mod_lt _ (by decide)⟩) ∘
    along (pt (wallAt b) y) (unitDir (wallAt b) n y)) 0

structure Charts (model : Model μ ν c g) where
  lift : Lifts H
  column : ∀ a (ha : a ∈ Column.group) z i, lift model.f a z i = Tiles.Atlas.U a ha (F z) i
  smooth : ∀ w, c.global w → c.lap w = g • c.u w → ∀ a ∈ Column.group, ∀ i z, ‖z‖ < 1 →
    DifferentiableAt ℝ (fun t => lift w a t i) z
  descent : ∀ w, c.global w → c.lap w = g • c.u w → ∀ a ∈ Column.group, ∀ s : Wall,
    ∀ i z, ‖z‖ < 1 → lift w a z i = lift w (a.times (side s)) (change s z) i

namespace Charts
variable (d : Charts model)

def read := observe d.lift

theorem entry (b : ℕ) (hb : b ∈ range 36) (i : ℕ) (hi : i < 8) (y : ℝ) (n : Bool) :
    d.read model.f b n i y = sign b n * (phase (tile b).2 i * raw b n i y) := by
  obtain ⟨w,a,_⟩ := valid b hb
  let k : Fin 8 := ⟨i,hi⟩
  let v := (perm _ a).symm k
  have eq : (⟨i%8,Nat.mod_lt _ (by decide)⟩ : Fin 8) = k := Fin.ext (Nat.mod_eq_of_lt hi)
  have e : (fun z => d.lift model.f (tile b).2 z k) =
      fun z => phase (tile b).2 i * F z v := by
    funext z
    rw [d.column _ a]
    rfl
  simp only [read,observe,eq,e]
  have h := (Tiles.Atlas.derivative n (wallAt b) y v).const_mul (phase (tile b).2 i)
  rw [Function.comp_def,h.deriv]
  unfold Tiles.Atlas.read
  rw [w]
  rfl

theorem finiteColumn : Transport (d.read model.f) where
  tangent b hb i hi y _ := by rw [d.entry b hb i hi y false];simp [sign]
  normal b hb i hi y _ := by rw [d.entry b hb i hi y true];simp [sign,mul_assoc]

#print axioms finiteColumn
end Charts
end Glass
end
end Klein.Stability

