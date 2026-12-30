import WProjections
import WEvaluation
import VBank
import QGMove

/-! # Changes of labels on the cut surface

Left translation of chamber labels commutes with right multiplication
by a wall reflection. An orientation-reversing translation exchanges
the two banks. We restore the bright label without changing the wall
or its parameter, so this permutation preserves arclength. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas Symmetry.Projective ComplexColumn
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 36000

def invFace (k : Symmetry.G) (x : Faces) : Faces := (relative k x.1,x.2)

theorem inv_move (k : Symmetry.G) (x : Faces) : invFace k (moveFace k x) = x :=
  Prod.ext ((relative k).apply_symm_apply x.1) rfl

theorem inv_preserving (k : Symmetry.G) : MeasurePreserving (invFace k) μ μ :=
  chamber.iso (relative k)

def flipped (k : Symmetry.G) : Bool := !(item k).sign

private theorem commute_wall (k i : Symmetry.G) (s : Wall) :
    relative k (reflect false s i) = reflect false s (relative k i) := by
  have e (j : Symmetry.G) : item (reflect false s j) = (item j).times (Column.side s) := by
    rw [enumeration,enumeration,crossing]
    rfl
  apply solve
  rw [e,e,← times_assoc _ _ _ (named k) (named _) (Atlas.wall s),times_relative]

private theorem color_relative (k : Symmetry.G) (i : Bright) :
    (Atlas.rep (relative k i.val)).sign = !(flipped k) := by
  have h := times_sign k (relative k i.val)
  rw [times_relative,enumeration i.val,i.property,enumeration (relative k i.val)] at h
  unfold flipped
  cases e : (item k).sign <;> simp_all

private def invBright (k : Symmetry.G) (s : Wall) (i : Bright) : Bright :=
  ⟨if flipped k then reflect false s (relative k i.val) else relative k i.val,by
    split
    · rename_i h
      rw [Atlas.sign,color_relative,h];rfl
    · rename_i h
      rw [color_relative]
      simp [h]⟩

private theorem bright_injective (k : Symmetry.G) (s : Wall) :
    Function.Injective (invBright k s) := by
  intro i j e
  have h := congrArg Subtype.val e
  apply Subtype.ext
  apply (relative k).injective
  simp only [invBright] at h
  split at h
  · exact (reflect false s).injective h
  · exact h

private def relabel (k : Symmetry.G) (e : Atlas.Bank) : Atlas.Bank :=
  (e.1,invBright k e.1 e.2)

private theorem relabel_bijective (k : Symmetry.G) : Function.Bijective (relabel k) := by
  apply Finite.injective_iff_bijective.mp
  rintro ⟨s,i⟩ ⟨t,j⟩ e
  have eq : s = t := congrArg Prod.fst e
  subst t
  exact Prod.ext rfl (bright_injective k s (congrArg Prod.snd e))

def invBank (k : Symmetry.G) (p : Sides) : Sides := (relabel k p.1,p.2)

theorem wall_relabel (k : Symmetry.G) (p : Sides) :
    segments.wall (invBank k p) = segments.wall p := rfl

theorem y_relabel (k : Symmetry.G) (p : Sides) :
    segments.y (invBank k p) = segments.y p := rfl

private theorem face_relabel (k : Symmetry.G) (p : Sides) :
    segments.face (invBank k p) =
      if flipped k then reflect false (segments.wall p) (relative k (segments.face p))
      else relative k (segments.face p) := rfl

theorem bank_relabel (k : Symmetry.G) (p : Sides) (b : Bool) :
    relative k (bankFace p b) = bankFace (invBank k p) (if flipped k then !b else b) := by
  cases b <;> cases e : flipped k <;>
    simp [bankFace,wall_relabel,face_relabel,e,commute_wall,reflect_twice]

private theorem count_relabel (k : Symmetry.G) :
    MeasurePreserving (relabel k) Measure.count Measure.count := by
  let σ := Equiv.ofBijective (relabel k) (relabel_bijective k)
  have m : Measurable σ := measurable_of_countable _
  change MeasurePreserving σ Measure.count Measure.count
  refine ⟨m,?_⟩
  ext s hs
  have e : σ ⁻¹' s = σ.symm '' s := by
    ext i
    exact ⟨fun u => ⟨σ i,u,σ.symm_apply_apply _⟩,by rintro ⟨x,hx,rfl⟩;simpa using hx⟩
  rw [Measure.map_apply m hs,e]
  exact Measure.count_injective_image σ.symm.injective s

theorem bank_preserving (k : Symmetry.G) : MeasurePreserving (invBank k) ν ν := by
  have m : MeasurePreserving (invBank k) (Measure.count.prod dy) (Measure.count.prod dy) :=
    (count_relabel k).prod (MeasurePreserving.id dy)
  refine ⟨m.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply m.measurable hs,ν,withDensity_apply _ (m.measurable hs),
    withDensity_apply _ hs]
  exact m.setLIntegral_comp_preimage hs sideWeight_cont.measurable.ennreal_ofReal

#print axioms inv_move
#print axioms inv_preserving
#print axioms bank_relabel
#print axioms wall_relabel
#print axioms y_relabel
#print axioms bank_preserving
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
