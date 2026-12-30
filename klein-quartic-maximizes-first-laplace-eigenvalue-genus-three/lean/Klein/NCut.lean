import MCharts
import NHex

/-! # The marked normal form without an arc classification
The homotopy statement for transverse arcs in ActualCut is replaced by
hexagons in the covering plane. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
  {a : Anchored D} {g c q : Mark.L} {rank : ℕ → ℕ}

namespace Joint

/-- Distinct cuffs are disjoint. -/
theorem cuffs_apart (m : Match C.surface g c q rank) {p r : ℕ} (hp : p ∈ c) (hr : r ∈ c)
    {s t : ℝ} (hit : C.path (rank p) s = C.path (rank r) t) : p = r := by
  obtain ⟨_,_,sub,_,dis,_⟩ := layoutFacts m.layout
  have no : cross p r = false := by
    simpa using List.all_eq_true.mp (List.all_eq_true.mp dis p hp) r hr
  have zero : C.surface.meet (rank p) (rank r) = 0 := by
    rw [m.meets _ (sub hp) _ (sub hr),if_neg (by simp [no])]
  apply m.inject (sub hp) (sub hr)
  by_contra ne
  exact (Nat.ne_of_gt ((C.surface.incidence _ _ ne).mpr ⟨_,_,hit⟩)) zero

structure HexCut (J : Frames a) (n : Primitive.Named g c q)
    (m : Match C.surface g c q rank) (x : Point) where
  template : Template D
  panels : ∀ j : Fin 7, Panels (template.connector n m) x (Strip.index j)
  lengths : ∀ k : Fin 12, k.val < 6 → 2*x k = l (rank (name c k.val))
  label : C.Point → Fin 4
  banks : ∀ t ∈ g, t ∉ c → BanksAt a rank c t (template.reversal * directions n m t) label
  hexagons : ∀ j : Fin 7, ∀ k ∈ slots c j,
    let p := prev (slots c j) k
    let B := template.connector n m
    Hexagon J c rank label (Rim.sink c j p).1 p k ((B.segment j p)⁻¹ * B.arm j p) (B.arm j k)

theorem HexCut.sliding {J : Frames a} {n : Primitive.Named g c q}
    {m : Match C.surface g c q rank} {x : Point} (A : HexCut J n m x)
    (sys : ∀ i, 3.92932 < l i) (short : ∀ i < 19, l i < 4.19)
    {t k : ℕ} (ht : t ∈ g) (tc : t ∉ c) (hk : k ∈ itineraryOf c t) :
    Sliding J (A.template.connector n m) t (A.template.reversal * directions n m t) k := by
  let w := itineraryOf c t
  let p := prev w k
  let j := circuitOf c t
  have sg := signedDir A.template.unit (dir_unit n m ht)
  have hp : p ∈ w := (rotates n j k hk).2.2
  have sub := (layoutFacts m.layout).2.2.1
  have inC {i} (hi : i ∈ w) : i ∈ c := ((Strip.check n).1 j).2.1 hi
  have b := (chronology (A.banks t ht tc) J n m sys short ht tc sg hp hk).mpr rfl
  have P := portion n m sys short ht tc sg hp hk b
  obtain ⟨_,inside⟩ := (A.banks t ht tc).inside J sg hp hk P
  letI := quotient a
  have u := (A.hexagons j k hk).slides sys (fun i hi => short _ (m.early i (sub hi)))
    (short _ (m.early t ht)) (inC hp) (inC hk) (fun _ hi _ hj _ _ => cuffs_apart m hi hj)
    sg P inside
  have wrap : (back (itineraryOf c t) (prev (itineraryOf c t) k)).tail = [] ↔
      k = (itineraryOf c t).headD 0 := wrap_iff n j hk
  unfold Sliding SlideAt
  dsimp only
  simp only [previousTime,wrap]
  exact u

/-- The development of the curves, once the reflected words are known. -/
def HexCut.develop {J : Frames a} {n : Primitive.Named g c q}
    {m : Match C.surface g c q rank} {x : Point} (A : HexCut J n m x)
    (mirror : MirrorWords (A.template.connector n m))
    (sys : ∀ i, 3.92932 < l i) (short : ∀ i < 19, l i < 4.19) : DevelopmentOn a n m x where
  template := A.template
  panels := A.panels
  mirror := mirror
  lengths := A.lengths
  place _ ht tc _ hk := (A.sliding sys short ht tc hk).place

#print axioms HexCut.sliding
#print axioms HexCut.develop
end Joint
end
end Klein.Pants.Weave.Paving

namespace Klein.CurveComparison
open Primitive Primitive.Lifted Pants.Weave.Paving
noncomputable section
set_option Elab.async false
variable {X M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K x : X} {model : E → X} {atlas : Pants.Atlas M K model}
    {l : ℕ → ℝ} {lam : ℝ} {C : Curves lam l}

def HexCharts (atlas : Pants.Atlas M K model) (x : X) (C : Curves lam l) : Prop :=
  ∀ g c q, ∀ n : Primitive.Named g c q, ∀ rank, ∀ m : Match C.cycles.surface g c q rank,
    ∃ p : M, atlas.forget p = x ∧ 
      ∃ A : Joint.HexCut C.frames n m (atlas.C.coord p), Nonempty (MirrorWords (A.template.connector n m))

theorem HexCharts.normal (h : HexCharts atlas x C)
    (sys : ∀ k, 3.92932 < l k) (short : ∀ k < 19, l k < 4.19) :
    MarkedNormalForm atlas x C := by
  intro g c q n rank m
  obtain ⟨p,hp,A,⟨w⟩⟩ := h g c q n rank m
  exact ⟨p,hp,⟨(A.develop w sys short).normal C.frames sys short⟩⟩

#print axioms HexCharts.normal
end
end Klein.CurveComparison
