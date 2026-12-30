import BWordAxis
import BChamber
import BCell

namespace Klein.CellComparison
open Primitive Primitive.Lifted Darts Pants.Weave.Paving Pf Pf.Homology Short Set
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4600000
set_option maxRecDepth 36000

/-! Index subsurfaces only by the triples that enter the comparison. -/
variable {l : ℕ → ℝ} {C : Cycles l} {D : Pants.Weave.Deck C.surface}
    {a : Anchored D}

structure Triple (C : Cycles l) where
  i : ℕ
  j : ℕ
  k : ℕ
  first : i ∈ family
  second : j ∈ family
  third : k ∈ family
  si : C.surface.simple i
  sj : C.surface.simple j
  sk : C.surface.simple k
  m : Marks C i j k

namespace Triple
variable (q : Triple C)
def point := C.path q.i q.m.I.s
def labels (a : Anchored D) (q : Triple C) := a.labels q.m
def cuffs (a : Anchored D) (q : Triple C) := uncapped (labels a q)
theorem count (a : Anchored D) (q : Triple C) : (cuffs a q).length + caps (labels a q) = 3 :=
  census (labels a q)
end Triple

open Triple
variable [TopologicalSpace C.Point]
structure Drawing (a : Anchored D) (q : Triple C) where
  seams : Seams q.point (cuffs a q).length
  clear : ∀ b, ∀ u ∈ [q.i,q.j,q.k], Disjoint (range (C.path u)) (rims seams.chart b)
  mesh : Mesh C.Point
  ambient : mesh.chi univ = -4
  extra : Arc → ℕ
  subdivision : FaceCount.Refines
    (FaceCount.bands (3 + ∑ t, extra t) (∑ t, (1+extra t)) (caps (labels a q)))
    (FaceCount.samplesIn mesh seams.region)

namespace Drawing
variable {q : Triple C} (d : Drawing a q)
theorem central : d.mesh.chi d.seams.region = -((cuffs a q).length : ℤ) := by
  have e := FaceCount.evaluate _ _ _ _ _ d.subdivision
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at e
  have n : Fintype.card Arc = 6 := by decide
  rw [n] at e
  have h := count a q
  omega

def genus := ((2 - d.mesh.chi d.seams.region - (cuffs a q).length : ℤ) / 2).toNat

theorem handle : d.genus = 1 := by
  unfold genus
  rw [d.central]
  omega
end Drawing

def domains (u : ∀ q : Triple C, Drawing a q) : Catalog C where
  Surface := Triple C
  inside q := (u q).seams.region
  genus q := (u q).genus
  holes q := (cuffs a q).length

#print axioms Drawing.handle

end
end Klein.CellComparison
