import WPerm
import WCoreDense

/-! # Pullback of a broken jet

All components in the chamber interior are pulled back by the same
permutation of faces. On an edge the traces are interchanged if the
symmetry reverses orientation. The recorded normal derivative then
changes sign because the convention singles out the first bank. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas Symmetry.Projective
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 36000

def bulkMove (k : Symmetry.G) : Bulk →ₗᵢ[ℝ] Bulk :=
  Lp.compMeasurePreservingₗᵢ ℝ (invFace k) (inv_preserving k)

def sideMove (k : Symmetry.G) : EdgeL →ₗᵢ[ℝ] EdgeL :=
  Lp.compMeasurePreservingₗᵢ ℝ (invBank k) (bank_preserving k)

theorem bulkMove_ae (k : Symmetry.G) (f : Bulk) :
    ∀ᵐ x ∂μ, bulkMove k f x = f (invFace k x) :=
  Lp.coeFn_compMeasurePreserving f (inv_preserving k)

theorem sideMove_ae (k : Symmetry.G) (f : EdgeL) :
    ∀ᵐ p ∂ν, sideMove k f p = f (invBank k p) :=
  Lp.coeFn_compMeasurePreserving f (bank_preserving k)

def transfer (k : Symmetry.G) (z : Raw) : Raw :=
  (bulkMove k z.1,fun i => bulkMove k (z.2.1 i),fun i j => bulkMove k (z.2.2.1 i j),
   fun b i => if flipped k && i then -sideMove k (bank (if flipped k then !b else b) i z)
     else sideMove k (bank (if flipped k then !b else b) i z),
   fun b => sideMove k (tanL (if flipped k then !b else b) z))

theorem transfer_cont (k : Symmetry.G) : Continuous (transfer k) := by
  unfold transfer
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ (Continuous.prodMk ?_
    (Continuous.prodMk ?_ ?_)))
  · fun_prop
  · fun_prop
  · fun_prop
  · apply continuous_pi
    intro b
    apply continuous_pi
    intro i
    dsimp only
    split <;> fun_prop
  · fun_prop

theorem bank_transfer (k : Symmetry.G) (z : Raw) (b i : Bool) :
    bank b i (transfer k z) =
      if flipped k && i then -sideMove k (bank (if flipped k then !b else b) i z)
      else sideMove k (bank (if flipped k then !b else b) i z) := rfl

theorem transfer_matches (k : Symmetry.G) (z : Raw) (h : Matches z) :
    Matches (transfer k z) := by
  intro i
  rw [bank_transfer,bank_transfer]
  cases e : flipped k <;> simp only [Bool.false_eq_true,if_false,if_true,Bool.not_true,
    Bool.not_false,h i]

theorem delta_transfer (k : Symmetry.G) (z : Raw) :
    delta (transfer k z) = bulkMove k (delta z) := by
  change -bulkMove k (hes false false z) - bulkMove k (hes true true z) =
    bulkMove k (-hes false false z - hes true true z)
  rw [map_sub,map_neg]

private theorem pull_bulk (k : Symmetry.G) {f : Bulk} {g : Faces → ℝ}
    (h : ∀ᵐ x ∂μ, f x = g x) : ∀ᵐ x ∂μ, bulkMove k f x = g (invFace k x) := by
  filter_upwards [bulkMove_ae k f,(inv_preserving k).quasiMeasurePreserving.ae h] with x hx hy
  exact hx.trans hy

private theorem pull_side (k : Symmetry.G) {f : EdgeL} {g : Sides → ℝ}
    (h : ∀ᵐ p ∂ν, f p = g p) : ∀ᵐ p ∂ν, sideMove k f p = g (invBank k p) := by
  filter_upwards [sideMove_ae k f,(bank_preserving k).quasiMeasurePreserving.ae h] with p hp hq
  exact hp.trans hq

private def traceValue (P : RealField) (p : Sides) (b i : Bool) :=
  let q := rtraceAt (P (bankFace p b)) (segments.wall p) i (segments.y p)
  if b then reverse i q else q

private theorem trace_ae {P : RealField} {z : Raw} (h : HasJet P z) (b i : Bool) :
    ∀ᵐ p ∂ν, bank b i z p = traceValue P p b i := by
  cases b
  · exact h.left i
  · exact h.right i

private theorem transfer_trace (k : Symmetry.G) {P : RealField} {z : Raw}
    (h : HasJet P z) (b i : Bool) :
    ∀ᵐ p ∂ν, bank b i (transfer k z) p = traceValue (fun j => P (relative k j)) p b i := by
  let r := if flipped k then !b else b
  filter_upwards [pull_side k (trace_ae h r i),Lp.coeFn_neg (sideMove k (bank r i z))]
    with p a n
  have eq : bank b i (transfer k z) p =
      if flipped k && i then -traceValue P (invBank k p) r i
      else traceValue P (invBank k p) r i := by
    rw [bank_transfer]
    split
    · exact n.trans (congrArg Neg.neg a)
    · exact a
  rw [eq]
  simp only [traceValue,wall_relabel,y_relabel,bank_relabel]
  cases e : flipped k <;> cases b <;> cases i <;> simp [r,e,reverse]

theorem transfer_jet (k : Symmetry.G) {P : RealField} {z : Raw} (h : HasJet P z) :
    HasJet (fun i => P (relative k i)) (transfer k z) where
  value := pull_bulk k h.value
  first i := pull_bulk k (h.first i)
  second i j := pull_bulk k (h.second i j)
  left i := transfer_trace k h false i
  right i := transfer_trace k h true i
  tangent b := by
    filter_upwards [pull_side k (h.tangent (if flipped k then !b else b))] with p hp
    rw [bank_relabel]
    exact hp

theorem transfer_mem (k : Symmetry.G) (w : D) : transfer k w.val ∈ D := by
  have core_map : Set.MapsTo (transfer k) core core := by
    rintro z ⟨P,d,h⟩
    exact ⟨_,fun i => d (relative k i),transfer_jet k h⟩
  have hc : closure core = (D : Set Raw) := closure_jets
  have m := core_map.closure (transfer_cont k)
  rw [hc] at m
  exact m w.property

#print axioms bulkMove_ae
#print axioms transfer_cont
#print axioms transfer_matches
#print axioms delta_transfer
#print axioms transfer_jet
#print axioms transfer_mem
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
