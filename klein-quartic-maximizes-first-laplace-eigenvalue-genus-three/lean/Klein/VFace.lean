import VSectorMass
import UDomain

/-! The cut surface is the disjoint union of the 336 closed chambers.
Its measure is counting measure on labels times the hyperbolic area of
the sector. Polar coordinates enter only to produce the spectral test point. -/
namespace Klein.Stability.Tiles.Triangulation.Standard
open Hurwitz MeasureTheory
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 28000

abbrev Faces := Symmetry.G × sector

instance : CompactSpace sector := isCompact_iff_compactSpace.mp sector_compact

def faceArea : Measure sector := Measure.comap Subtype.val hyperbolicPatch

theorem faceArea_univ : faceArea Set.univ = ENNReal.ofReal (Real.pi/42) := by
  rw [faceArea,comap_subtype_coe_apply sector_compact.measurableSet,
    Set.image_univ,Subtype.range_coe,sector_area]

instance : IsFiniteMeasure faceArea := ⟨by rw [faceArea_univ]; exact ENNReal.ofReal_lt_top⟩

def μ : Measure Faces := Measure.count.prod faceArea

instance : IsFiniteMeasure μ := by unfold μ; infer_instance

#synth BorelSpace Faces
#synth T2Space Faces
#synth SecondCountableTopology Faces
#synth CompactSpace Faces
#synth IsFiniteMeasure μ

def point (z : sector) : KDensity.Point where
  r := ‖z.val‖
  θ := Complex.arg z.val
  nonneg := norm_nonneg _
  radius := (sector_radius z.property).trans (by norm_num)

theorem coord (z : sector) : diskCoord (point z) = z.val := by
  apply Complex.ext <;>
    simp [point,diskCoord,osc,Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]

theorem face_preserving : MeasurePreserving (Subtype.val : sector → ℂ)
    faceArea (hyperbolicPatch.restrict sector) :=
  ⟨measurable_subtype_coe,map_comap_subtype_coe sector_compact.measurableSet _⟩

def chamber : Atlas.Chamber μ where
  T := sector
  area := faceArea
  point := point
  area_formula := by rw [measureReal_def,faceArea_univ,ENNReal.toReal_ofReal (by positivity)]
  cut := MeasurableEquiv.refl _
  split := MeasurePreserving.id μ

theorem trial (x : Faces) : diskCoord (chamber.pointAt x) = x.2.val := coord x.2

theorem mass : μ.real Set.univ = 8*Real.pi := chamber.area_total

variable {B H : Type} [MeasurableSpace B] {ν : Measure B} [IsFiniteMeasure ν]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {g : ℝ}

theorem cut {a : Triangulation H μ ν g} (h : a.chamber = chamber) : Cut a sector := by
  constructor
  · unfold Triangulation.label
    rw [h]
    exact continuous_fst
  · rw [h]
    simp only [trial]
    exact continuous_subtype_val.comp continuous_snd
  · rw [h]
    change Set.range (fun z : sector => diskCoord (point z)) = sector
    simp only [coord,Subtype.range_coe]
  · rw [h]
    change Function.Injective (fun z : sector => diskCoord (point z))
    simp only [coord]
    exact Subtype.val_injective
  · rw [h]
    change MeasurePreserving (fun z : sector => diskCoord (point z))
      faceArea (hyperbolicPatch.restrict sector)
    simp only [coord]
    exact face_preserving

/-- On one label the projection onto the sector preserves the area of every set. -/
theorem face_area_of_label (i : Symmetry.G) (E : Set Faces) (h : ∀ x ∈ E, x.1 = i) :
    hyperbolicPatch ((fun x : Faces => x.2.val) '' E) = μ E := by
  have eq : ({i} : Set Symmetry.G) ×ˢ (Prod.snd '' E) = E := by
    ext x
    constructor
    · rintro ⟨(hx : x.1 = i),y,hy,he⟩
      exact (show y = x from Prod.ext ((h y hy).trans hx.symm) he) ▸ hy
    · exact fun hx => ⟨h x hx,x,hx,rfl⟩
  calc
    _ = faceArea (Prod.snd '' E) := by
      rw [faceArea,comap_subtype_coe_apply sector_compact.measurableSet,Set.image_image]
    _ = μ (({i} : Set Symmetry.G) ×ˢ (Prod.snd '' E)) := by
      rw [μ,Measure.prod_prod,Measure.count_singleton,one_mul]
    _ = μ E := by rw [eq]

theorem face_area (i : Symmetry.G) (E : Set Faces) (_c : IsCompact E)
    (h : ∀ x ∈ E, x.1 = i) :
    hyperbolicPatch ((fun x : Faces => x.2.val) '' E) = μ E :=
  face_area_of_label i E h

#print axioms trial
#print axioms mass
#print axioms cut
#print axioms face_area
end
end Klein.Stability.Tiles.Triangulation.Standard
