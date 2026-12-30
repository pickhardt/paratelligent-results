import WGreen

/-! A countable scalar eigenbasis and a countable boundary basis give
isometric encodings. The algebraic identification of the operator
domain with the ambient space is independent of these encodings. -/
namespace Klein.Stability.Tiles.Triangulation.Standard.Broken
open MeasureTheory Atlas
open scoped RealInnerProductSpace Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4900000
set_option maxRecDepth 37000

structure Eigenbasis (g : ℝ) where
  scalar : ScalarSpectrum g
  mode : ℕ → D
  global : ∀ i, Matches (mode i).val
  eigen : ∀ i, delta (mode i).val = scalar.eigen i • includeL (mode i)
  orthonormal : Orthonormal ℝ (includeL ∘ mode)
  dense : ⊤ ≤ (Submodule.span ℝ (Set.range (includeL ∘ mode))).topologicalClosure

variable {g : ℝ}

def Eigenbasis.basis (b : Eigenbasis g) : HilbertBasis ℕ ℝ Bulk :=
  HilbertBasis.mk b.orthonormal b.dense

structure Coding where
  graph : Graph
  basis : HilbertBasis ℕ ℝ Bulk
  edge : HilbertBasis ℕ ℝ EdgeL

namespace Coding
variable (c : Coding)

def encode : EdgeL ≃ₗᵢ[ℝ] Bulk := encodeTo c.basis c.edge
def pack (f : Raw →L[ℝ] Bulk) := f.toLinearMap.comp c.graph.jet
def side (f : Raw →L[ℝ] EdgeL) :=
  c.encode.toLinearEquiv.toLinearMap.comp (f.toLinearMap.comp c.graph.jet)

def gradL := double c.basis (c.pack (grad false)) (c.pack (grad true))
def hessL := double c.basis (double c.basis (c.pack (hes false false)) (c.pack (hes false true)))
    (double c.basis (c.pack (hes true false)) (c.pack (hes true true)))
def both (b : Bool) := double c.basis (c.side (bank false b)) (c.side (bank true b))
def allD := double c.basis (c.both true) (double c.basis (c.side (tanL false)) (c.side (tanL true)))

theorem side_apply (f : Raw →L[ℝ] EdgeL) (x) :
    c.side f x = c.encode (f (c.graph.jet x)) := rfl
theorem pack_apply (f : Raw →L[ℝ] Bulk) (x) :
    c.pack f x = f (c.graph.jet x) := rfl

theorem both_norm (x : Bulk) (b : Bool) :
    ‖c.both b x‖^2 = ‖bank false b (c.graph.jet x)‖^2 + ‖bank true b (c.graph.jet x)‖^2 := by
  simp only [both,double_apply,couple_norm,side_apply,LinearIsometryEquiv.norm_map]

theorem allD_norm (x : Bulk) :
    ‖c.allD x‖^2 = (‖bank false true (c.graph.jet x)‖^2 + ‖bank true true (c.graph.jet x)‖^2)
    + (‖tanL false (c.graph.jet x)‖^2 + ‖tanL true (c.graph.jet x)‖^2) := by
  simp only [allD,double_apply,couple_norm,both_norm,side_apply,LinearIsometryEquiv.norm_map]

theorem frame_bound (x : Bulk) :
    ‖c.side (bank false true) x‖^2 + ‖c.side (bank true true) x‖^2 ≤ ‖c.allD x‖^2 := by
  rw [allD_norm,side_apply,side_apply,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
  exact le_add_of_nonneg_right (by positivity)

theorem green (a : Laws) (x y : Bulk) :
    ⟪c.gradL x,c.gradL y⟫ = ⟪c.pack delta x,c.pack valL y⟫ +
      ⟪c.side (bank false true) x,c.side (bank false false) y⟫ -
      ⟪c.side (bank true true) x,c.side (bank true false) y⟫ := by
  simp only [gradL,double_apply,couple_inner,side_apply,LinearIsometryEquiv.inner_map_map]
  exact a.parts (c.graph.index x) (c.graph.index y)

theorem bochner (x : Bulk) (v : c.side (bank false false) x = c.side (bank true false) x)
    (n : c.side (bank false true) x = c.side (bank true true) x) :
    ‖c.hessL x‖^2 = ‖c.pack delta x‖^2 + ‖c.gradL x‖^2 := by
  simp only [hessL,gradL,double_apply,couple_norm]
  refine c.graph.bochner (c.graph.index x) ?_
  intro b
  cases b
  · exact c.encode.injective v
  · exact c.encode.injective n

#print axioms green
#print axioms bochner
end Coding
end
end Klein.Stability.Tiles.Triangulation.Standard.Broken
