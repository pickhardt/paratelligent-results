import RGroup

/-! Multiplication in the integral basis 1, I, J, IJ. The structure constants
are polynomials in the trace parameter. -/
namespace Klein.Stability.Tiles.Triangulation.Hurwitz
open scoped ComplexConjugate
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3400000
set_option maxRecDepth 28000

variable (q p : Hurwitz)

private theorem negative {f : ℝ → ℝ} (h : IntegralCubic f) : IntegralCubic (fun x => -f x) := by
  simpa only [sub_self,zero_sub] using (IntegralCubic.one.sub IntegralCubic.one).sub h

def mul : Hurwitz where
  a x := q.a x*p.a x - q.b x*p.b x - q.c x*p.c x - t x*q.c x*p.b x - q.d x*p.b x - q.d x*p.d x
  b x := q.a x*p.b x + q.b x*p.a x + q.c x*p.b x + q.c x*p.d x - t x*q.d x*p.b x - q.d x*p.c x
  c x := q.a x*p.c x + q.c x*p.a x - q.b x*p.d x + q.c x*p.c x - t x*q.c x*p.d x + q.d x*p.b x
  d x := q.a x*p.d x + q.d x*p.a x + q.b x*p.c x - q.c x*p.b x + q.d x*p.c x - t x*q.d x*p.d x
  ia := (((((q.ia.mul p.ia).sub (q.ib.mul p.ib)).sub (q.ic.mul p.ic)).sub
    ((integral_t.mul q.ic).mul p.ib)).sub (q.id.mul p.ib)).sub (q.id.mul p.id)
  ib := (((((q.ia.mul p.ib).add (q.ib.mul p.ia)).add (q.ic.mul p.ib)).add
    (q.ic.mul p.id)).sub ((integral_t.mul q.id).mul p.ib)).sub (q.id.mul p.ic)
  ic := (((((q.ia.mul p.ic).add (q.ic.mul p.ia)).sub (q.ib.mul p.id)).add
    (q.ic.mul p.ic)).sub ((integral_t.mul q.ic).mul p.id)).add (q.id.mul p.ib)
  id := (((((q.ia.mul p.id).add (q.id.mul p.ia)).add (q.ib.mul p.ic)).sub
    (q.ic.mul p.ib)).add (q.id.mul p.ic)).sub ((integral_t.mul q.id).mul p.id)

def adj : Hurwitz where
  a x := q.a x + q.c x - t x*q.d x
  b x := -q.b x
  c x := -q.c x
  d x := -q.d x
  ia := (q.ia.add q.ic).sub (integral_t.mul q.id)
  ib := negative q.ib
  ic := negative q.ic
  id := negative q.id

def flip : Hurwitz where
  a x := q.a x + q.c x
  b x := -q.b x - q.d x
  c x := -q.c x
  d := q.d
  ia := q.ia.add q.ic
  ib := (negative q.ib).sub q.id
  ic := negative q.ic
  id := q.id

def neg : Hurwitz where
  a x := -q.a x
  b x := -q.b x
  c x := -q.c x
  d x := -q.d x
  ia := negative q.ia
  ib := negative q.ib
  ic := negative q.ic
  id := negative q.id

#print axioms mul
end
end Klein.Stability.Tiles.Triangulation.Hurwitz

