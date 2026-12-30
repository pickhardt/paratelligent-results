import NCut
import NSeparate

/-! # The marked normal form from loop relations
The hexagons in HexCut are replaced by the relation between the three
boundary loops of each pair of pants. The labels of the pants, and the way
the curves pass through them, are read from the cut in the curve record. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
open Filter Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
  {a : Anchored D} {g c q : Mark.L} {rank : ℕ → ℕ}

namespace Joint

/-- The reversal R makes every circuit enter the labelled pants in the reference order. -/
def Follows {J : Frames a} (n : Primitive.Named g c q) (m : Match C.surface g c q rank)
    (label : C.Point → Fin 4) (R : ℤ) : Prop :=
  Mark.Sign R ∧ ∃ L : Labels J c rank label,
    (∀ j : Fin 7, ∀ p ∈ slots c j,
      L.into p (R*(directions n m p*flow c j p)) = (Rim.sink c j p).1) ∧
    ∀ t ∈ g, t ∉ c → BanksAt a rank c t (R*directions n m t) label

theorem embedded_cuffs (m : Match C.surface g c q rank) (sys : ∀ i, 3.92932 < l i)
    (short : ∀ i < 19, l i < 4.19) : (c.map rank).Nodup ∧ C.embedded (c.map rank) := by
  obtain ⟨_,nd,sub,_,_,_⟩ := layoutFacts m.layout
  refine ⟨nd.map_on fun p hp r hr e => m.inject (sub hp) (sub hr) e,?_,?_⟩
  · intro i hi r hr s hs e
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
    exact short_inj C sys (short _ (m.early p (sub hp)))
      (abs_lt.mpr ⟨by linarith only [hr.2,hs.1],by linarith only [hs.2,hr.1]⟩) e
  · intro i hi j hj ne r s e
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
    obtain ⟨p',hp',rfl⟩ := List.mem_map.mp hj
    exact ne (by rw [cuffs_apart m hp hp' e])

/-- The cut of the surface supplies the labels and the reversal. -/
theorem read_labels (J : Frames a) (T : TopologyOn a) {lam : ℝ} {W : Weak lam C.Point}
    {A : Spline.Area W} (cut : ∀ c : Mark.L, c.Nodup → C.embedded c → Banks T A c)
    (n : Primitive.Named g c q) (m : Match C.surface g c q rank)
    (sys : ∀ i, 3.92932 < l i) (short : ∀ i < 19, l i < 4.19) :
    ∃ label R, Follows (J := J) n m label R := by
  obtain ⟨nd,em⟩ := embedded_cuffs m sys short
  let b := cut _ nd em
  obtain ⟨label,⟨L⟩⟩ := labels J T n m b.patches b.potentials sys short
  obtain ⟨R,s,e,h⟩ := L.banks n m sys short
  exact ⟨label,R,s,L,e,h⟩

/-- What is still needed on one marked surface. No label occurs here. -/
structure LoopCut (J : Frames a) (n : Primitive.Named g c q)
    (m : Match C.surface g c q rank) (x : Point) (R : ℤ) where
  template : Template D
  oriented : template.reversal = R
  panels : ∀ j : Fin 7, Panels (template.connector n m) x (Strip.index j)
  lengths : ∀ k : Fin 12, k.val < 6 → 2*x k = l (rank (name c k.val))
  loops : ∀ j : Fin 7, ∀ k ∈ slots c j,
    let p := prev (slots c j) k
    let B := template.connector n m
    Loop D c rank p k ((B.segment j p)⁻¹ * B.arm j p) (B.arm j k)

def LoopCut.hex {J : Frames a} {n : Primitive.Named g c q}
    {m : Match C.surface g c q rank} {x : Point} {R : ℤ} (A : LoopCut J n m x R)
    {label : C.Point → Fin 4} (F : Follows (J := J) n m label R)
    (sys : ∀ i, 3.92932 < l i) (short : ∀ i < 19, l i < 4.19) : HexCut J n m x where
  template := A.template
  panels := A.panels
  lengths := A.lengths
  label := label
  banks := by rw [A.oriented]; exact F.2.choose_spec.2
  hexagons j k hk := by
    have sub := (layoutFacts m.layout).2.2.1
    have hp : prev (slots c j) k ∈ slots c j := (rotates n j k hk).2.2
    have inC {i} (hi : i ∈ slots c j) : i ∈ c := ((Strip.check n).1 j).2.1 hi
    have po := prev_other n j hk
    have join : (Rim.sink c j (prev (slots c j) k)).1 = (Rim.source c j k).1 :=
      (by_pant n j hp hk).mpr po.2.symm
    have vp := ((ends n j _ hp).2.2 (Rim.sink c j (prev (slots c j) k)).1).mpr (Or.inr rfl)
    have vk := ((ends n j k hk).2.2 (Rim.sink c j (prev (slots c j) k)).1).mpr (Or.inl join)
    exact Classical.choose ((A.loops j k hk).hexagon J label _ (inC hp) (inC hk)
      po.1 sys (fun i hi => short _ (m.early i (sub hi)))
      (fun _ hi _ hj _ _ => cuffs_apart m hi hj)
      (fun T ok clear onP onK seen =>
        F.2.choose.beyond n (inC hp) (inC hk) po.1 vp vk T ok clear onP onK seen))

#print axioms read_labels
#print axioms LoopCut.hex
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

/-- One chart for each match. The reversal is the one read from the cut. -/
def LoopCharts (atlas : Pants.Atlas M K model) (x : X) (C : Curves lam l) : Prop :=
  ∀ g c q, ∀ n : Primitive.Named g c q, ∀ rank, ∀ m : Match C.cycles.surface g c q rank,
    ∀ label R, Joint.Follows (J := C.frames) n m label R →
      ∃ p : M, atlas.forget p = x ∧ 
        ∃ A : Joint.LoopCut C.frames n m (atlas.C.coord p) R,
          Nonempty (MirrorWords (A.template.connector n m))

theorem LoopCharts.normal (h : LoopCharts atlas x C)
    (sys : ∀ k, 3.92932 < l k) (short : ∀ k < 19, l k < 4.19) :
    MarkedNormalForm atlas x C := by
  refine HexCharts.normal ?_ sys short
  intro g c q n rank m
  obtain ⟨label,R,F⟩ := Joint.read_labels C.frames C.top C.cut n m sys short
  obtain ⟨p,hp,A,w⟩ := h g c q n rank m label R F
  exact ⟨p,hp,A.hex F sys short,w⟩

#print axioms LoopCharts.normal
end
end Klein.CurveComparison
