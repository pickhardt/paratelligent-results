import MWBasis
import MCShort
/-! Only single curves and pairs occur in the marking law. The
coordinates refer to a symplectic basis on the embedded torus.
The height is the unsigned trace as a function of unoriented slope. -/
namespace Klein.Spline.Deck.Patches
open MeasureTheory Real Torus Axis Set Finset
open scoped ENNReal
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 32000

namespace Window

open Primitive.Lifted Klein.Pf.Homology Darts
variable {l : ℕ → ℝ} {lam : ℝ}
variable {u : Cycles l} {Y : Catalog u} {S : Y.Surface} {i j k : ℕ}

def Interior (Y : Catalog u) (S : Y.Surface) (i : ℕ) :=
  Y.carries S i ∧ u.surface.simple i ∧ u.v i ≠ 0

structure Marking (Y : Catalog u) (S : Y.Surface) where
  A : Coordinates
  B : Coordinates
  symp : intersection A B = 1
  v : ℕ → Slope
  homology : ∀ i, Interior Y S i → u.v i = embed A B (v i)
  height : Slope → ℝ
  rev : ∀ z, height (-z) = height z
  length : ∀ i, Interior Y S i → height (v i) = 2*cosh (l i/2)
  product : ∀ i j, Interior Y S i → Interior Y S j → u.surface.meet i j = 1 →
    ∀ s t, u.path i s = u.path j t → ∀ e : ℝ, (e = 1 ∨ e = -1) →
    |tr (Axis.mul (spin (u.tangent i s) (l i/2)) (spin (u.tangent j t) (e*(l j/2))))| =
    height (if e = 1 then v i + v j else v i - v j)

namespace Marking
variable (m : Marking Y S)
theorem count (hi : Interior Y S i) (hj : Interior Y S j) (h : u.surface.meet i j ≤ 1) :
    (wedge (m.v i) (m.v j)).natAbs = u.surface.meet i j := by
  have w : (intersection (u.v i) (u.v j)).natAbs = u.surface.meet i j := u.surface.absolute h
  rw [m.homology i hi,m.homology j hj,symplectic m.symp] at w
  exact w

variable {W : Primitive.Weak lam u.Point} (d : Division u W) (bounds : Short.Bounds l)
    (gap : 2.617 ≤ lam)
include d bounds gap in
theorem neighbors (hi : Interior Y S i) (hj : Interior Y S j) (ri : i < 19) (rj : j < 19) (ne : i ≠ j) :
    adjacent (m.v i) (m.v j) := by
  have h := d.shortMeet bounds ri rj
  have c := m.count hi hj h
  unfold adjacent
  by_contra e
  have z : wedge (m.v i) (m.v j) = 0 := by omega
  have a := m.homology i hi
  have b := m.homology j hj
  rcases parallel z with p|p|p
  · apply d.shortOdd bounds ri; rw [a]; exact even_embed m.A m.B p
  · apply d.shortOdd bounds rj; rw [b]; exact even_embed m.A m.B p
  · apply d.shortDistinct bounds gap ri rj ne (by omega)
    intro t
    rw [a,b,← show embed m.A m.B (m.v i + m.v j) t =
        embed m.A m.B (m.v i) t + embed m.A m.B (m.v j) t by
      simp only [embed,Prod.fst_add,Prod.snd_add];ring]
    exact even_embed m.A m.B p t

theorem meeting (hi : Interior Y S i) (hj : Interior Y S j) (hk : Interior Y S k)
    (ne : i ≠ j) (h : u.surface.meet i j ≤ 1)
    (a : adjacent (m.v i) (m.v j)) (b : adjacent (m.v i) (m.v k)) (c : adjacent (m.v j) (m.v k)) :
    Nonempty (Hit u.toFamily i j k) := by
  have once : u.surface.meet i j = 1 := (m.count hi hj h).symm.trans a
  obtain ⟨s,t,w⟩ := (u.surface.incidence i j ne).mp (show 0 < u.surface.meet i j by omega)
  refine ⟨⟨s,t,w,?_⟩⟩
  have law := m.product i j hi hj once s t w
  have len := m.length k hk
  rcases farey a b c with z|z|z|z
  · exact ⟨1,Or.inl rfl,(law 1 (Or.inl rfl)).trans (by rw [if_pos rfl,← z,len])⟩
  · exact ⟨1,Or.inl rfl,(law 1 (Or.inl rfl)).trans (by rw [if_pos rfl,← m.rev,← z,len])⟩
  · exact ⟨-1,Or.inr rfl,(law (-1) (Or.inr rfl)).trans (by rw [if_neg (by norm_num),← z,len])⟩
  · exact ⟨-1,Or.inr rfl,(law (-1) (Or.inr rfl)).trans (by rw [if_neg (by norm_num),← m.rev,← z,len])⟩

include m d bounds gap in
theorem triangle (ij : i < j) (jk : j < k) (rk : k < 19)
    (ci : Y.carries S i) (cj : Y.carries S j) (ck : Y.carries S k) :
    Nonempty (Triangle u.toFamily i j k) := by
  have ri := ij.trans (jk.trans rk)
  have rj := jk.trans rk
  have hi : Interior Y S i := ⟨ci,d.shortSimple bounds ri,d.shortNonzero bounds ri⟩
  have hj : Interior Y S j := ⟨cj,d.shortSimple bounds rj,d.shortNonzero bounds rj⟩
  have hk : Interior Y S k := ⟨ck,d.shortSimple bounds rk,d.shortNonzero bounds rk⟩
  have a := m.neighbors d bounds gap hi hj ri rj ij.ne
  have b := m.neighbors d bounds gap hi hk ri rk (ij.trans jk).ne
  have c := m.neighbors d bounds gap hj hk rj rk jk.ne
  obtain ⟨x⟩ := m.meeting hi hj hk ij.ne (d.shortMeet bounds ri rj) a b c
  obtain ⟨y⟩ := m.meeting hi hk hj (ij.trans jk).ne (d.shortMeet bounds ri rk) b a c.symm
  obtain ⟨z⟩ := m.meeting hj hk hi jk.ne (d.shortMeet bounds rj rk) c a.symm b.symm
  exact ⟨⟨x,y,z⟩⟩
#print axioms triangle
end Marking

end Window
end
end Klein.Spline.Deck.Patches
