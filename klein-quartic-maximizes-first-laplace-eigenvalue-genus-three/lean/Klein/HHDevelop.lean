import HHCorner

/-! # Straight lifts and individual boundary components -/
namespace Klein.Primitive
open Pf Pf.Homology Short Real
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

variable {l : ℕ → ℝ} {a : Surface l}
structure Chart (a : Surface l) where
  project : ℝ → ℝ → a.Point
  slope : ℝ
  bound : slope^2 ≤ 1

namespace Chart
variable (c : Chart a)
def disk (x y : ℝ) := x^2 + 2*c.slope*x*y + y^2 < 1

theorem segment (x y : ℝ) (h : c.disk x 0) (k : c.disk 0 y) (t : ℝ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : c.disk ((1-t)*x) (t*y) := by
  simp only [disk,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero,zero_mul,zero_add] at h k
  have v : 0 ≤ x^2-2*c.slope*x*y+y^2 := by
    linarith only [sq_nonneg (x-c.slope*y),mul_nonneg (sub_nonneg.mpr c.bound) (sq_nonneg y)]
  have u := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) v
  have m : 0 < (1-t)*(1-x^2)+t*(1-y^2) := by
    rcases eq_or_lt_of_le ht.1 with e|p
    · rw [← e];linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h.le))
      (mul_pos p (sub_pos.mpr k))
  unfold disk
  linarith only [m,u]

def plane : Plane a.meet where
  domain := c.disk
  segment := c.segment
  lies i x y := a.track i (c.project x y)
  projects i j ne _ _ u v := by
    obtain ⟨r,e⟩ := u
    obtain ⟨s,f⟩ := v
    exact (a.incidence _ _ ne).mpr ⟨r,s,e.trans f.symm⟩

/-- A lift meeting the horizontal and vertical axes. Its tangent vector
is (u,v). Both intersection signs are read by determinants in the
oriented chart, even if the two intercepts coincide. -/
structure Line (c : Chart a) (i j k : ℕ) where
  x : ℝ
  t : ℝ
  u : ℝ
  v : ℝ
  left : c.disk x 0
  right : c.disk 0 (t*v)
  hit : x + t*u = 0
  orient : 0 < (intersection (a.v k) (a.v i):ℝ)*(-v) ∧
    0 < (intersection (a.v k) (a.v j):ℝ)*u
  lift : ∀ r, c.disk (x + r*u) (r*v) → a.track k (c.project (x + r*u) (r*v))

def Line.chord {i j k : ℕ} {c : Chart a} (d : Line c i j k) :
    Chord c.plane k (intersection (a.v k) (a.v i)) (intersection (a.v k) (a.v j)) where
  x := d.x
  y := d.t*d.v
  left := d.left
  right := d.right
  a := -d.v
  b := d.u
  signA := d.orient.1
  signB := d.orient.2
  line := by linear_combination -d.v*d.hit
  lies r s m e := by
    have nz : d.v ≠ 0 := by
      intro h
      have u := d.orient.1
      rw [h,neg_zero,mul_zero] at u
      exact lt_irrefl _ u
    have f : d.x + s / d.v * d.u = r := by field_simp;linear_combination e
    have g : s / d.v * d.v = s := div_mul_cancel₀ s nz
    have p := d.lift (s/d.v)
    rw [f,g] at p
    exact p m
end Chart

structure Triangle (D : PolygonLaw a) (p β : ℝ) (z : Coordinates) where
  index : Option ℕ
  disk : index = none → 0 ≤ π-3*β ∧ ∀ t, z t % 2 = 0
  essential : ∀ i, index = some i → D.annulus 3 p (3*(π-β)) i ∧
    ∀ t, a.v i t % 2 = z t % 2

def Triangle.face {D : PolygonLaw a} {p β z} (u : Triangle D p β z) :
    Face l a.v a.simple β p z where
  index := u.index
  cap h := ⟨sub_nonneg.mp (u.disk h).1,(u.disk h).2⟩
  edge i h := by
    obtain ⟨k,e⟩ := u.essential i h
    obtain ⟨s,w⟩ := D.straighten _ _ _ _ k
    refine ⟨s,e,?_⟩
    norm_num at w
    rwa [show 3*(π-β)/6 = π/2-β/2 by ring,cos_pi_div_two_sub] at w

/-- The area of the regular hexagon of the same perimeter bounds
the area of a complementary hexagonal disk. -/
inductive Six (D : PolygonLaw a) (P β : ℝ) (z : Coordinates) : Type
  | boundary (i : ℕ) (ann : D.annulus 6 P (6*β) i)
  | disk (θ : ℝ) (pos : 0 ≤ θ) (area : 0 < 6*β-2*π)
      (bound : 6*β-2*π ≤ 4*π-6*(2*θ)) (regular : sin θ * cosh (P/12) = cos (π/6))
      (null : ∀ t, z t % 2 = 0)

def Six.diskCase {D : PolygonLaw a} {P β z} (h : Six D P β z) :=
  match h with
  | .disk .. => True
  | .boundary .. => False

theorem Six.read {D : PolygonLaw a} {P β z} (h : Six D P β z) :
    ∃ b : Hexagon l P β z, b.capped → h.diskCase := by
  cases h with
  | boundary i ann =>
    have w := (D.straighten _ _ _ _ ann).2
    norm_num at w
    rw [show 6*β/12 = β/2 by ring] at w
    exact ⟨.edge i w,fun x => x⟩
  | disk θ pos area bound reg null =>
    exact ⟨.cap θ (by linarith) null pos reg (by linarith),fun _ => trivial⟩

#print axioms Chart.Line.chord
#print axioms Triangle.face
#print axioms Six.read
end
end Klein.Primitive
