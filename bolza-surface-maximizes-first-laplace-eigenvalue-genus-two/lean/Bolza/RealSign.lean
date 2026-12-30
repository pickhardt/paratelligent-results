import RealMotion
import RealPositive

/-! Detect orientation by the sign of the Hodge norm. Transport a
column before knowing the sign on integral cohomology. A negative
sign would force nonpositive area on the transported column, which
contradicts the quantitative calculation in the original marking. -/
namespace Bolza.Geo
open PC PC.MarkedCycles PeriodHodge MeasureTheory
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

private theorem scalar_ext (f g : Ambient →ₗ[ℂ] ℂ)
    (h : ∀ u : Lattice, f (Change.castVec u) = g (Change.castVec u)) : f = g := by
  apply LinearMap.ext
  intro x
  have e : (∑ i : Fin 4, x i • Change.castVec (Pi.single i 1)) = x := by
    funext j
    simp [Change.castVec,Finset.sum_apply,Pi.single_apply]
  calc
    f x = f (∑ i : Fin 4, x i • Change.castVec (Pi.single i 1)) := congrArg f e.symm
    _ = g (∑ i : Fin 4, x i • Change.castVec (Pi.single i 1)) := by
      simp only [map_sum,map_smul,h]
    _ = g x := congrArg g e

theorem reverse_cross (e : Change) (h : ∀ u v, symplectic u v = -symplectic (e u) (e v))
    (u v : Ambient) : cross (Change.complexify e u) (Change.complexify e v) = -cross u v := by
  have f (x : Lattice) :
      (cross (Change.complexify e (Change.castVec x))).comp (Change.extend e) =
        -cross (Change.castVec x) := by
    apply scalar_ext
    intro y
    rw [LinearMap.comp_apply,Change.compatible,Change.on_lattice,cross_int,
      LinearMap.neg_apply,cross_int, h x y,Int.cast_neg,neg_neg]
  have g : (cross.flip (Change.complexify e v)).comp (Change.extend e) = -cross.flip v := by
    apply scalar_ext
    intro x
    exact DFunLike.congr_fun (f x) v
  exact DFunLike.congr_fun g u

variable {a : Parameters} {t : DiskProduct (actual a).cover.π} {c : Cycles}

def frame (t : DiskProduct (actual a).cover.π) (c : Cycles) : ProductFrame a where
  T := (actual a).T
  F := t.F
  cover := (actual a).cover
  trivialize := t.trivialize
  over := t.over
  read := reading t c
  free := read_free t c

theorem read_end (t : DiskProduct (actual a).cover.π) (c : Cycles) (i : Fin 4) :
    (actual a).coords t (reading t c) 1
      (param (circles i).x ((circles i).moving a 1)) = c.start (circles i) := by
  have eq := MarkedCycles.constant (fun u => ⟨(frame t c).chart u⟩)
    (a.along (circles i)) (a.along_joint _ (circles_round i))
    (a.along_closed _) (a.along_fiber _) 1 0
  rw [a.along_one,a.along_zero] at eq
  exact eq.trans (read_start t c (circles i))

namespace Motion
variable (m : Motion t c) (r : Reference) (γ : ∀ i, r.γ i = c.start (circles i))
    {L : PeriodSpace} (d : c.Abelian (Quintic.target a) L)

include γ in
theorem column (j : Fin 2) :
    r.marking (Change.complexify m.e (d.period (fun x => x^j.val))) = Fixed.column a j := by
  apply Fixed.readout.injective
  rw [Fixed.column,LinearEquiv.apply_symm_apply]
  change Fixed.periods (r.marking _) = _
  rw [r.compare]
  funext i
  have v := m.integrate d _ (a.moving_form j) _ _ (a.end_regular _ (circles_round i))
  rw [read_end,← γ] at v
  exact v

include γ d in
theorem oriented (p : r.Canonical)
    (pos : ∀ v ∈ L.hol, 0 ≤ (factor * cross v (bar v)).re) :
    ∀ u v, symplectic u v = symplectic (m.e u) (m.e v) := by
  rcases m.sign with h|h
  · exact h
  exfalso
  let v := d.period (fun x => x^(0:Fin 2).val)
  have le : 0 ≤ (factor * cross v (bar v)).re :=
    pos _ (d.hol _ (Quintic.first (a.moving_form 0)))
  have bad := column_positive_direct a
  rw [← m.column r γ d 0,← Reference.Canonical.conjugate,p.pairing] at bad
  have real : bar (Change.complexify m.e v) = Change.complexify m.e (bar v) :=
    (Change.real m.e v).symm
  change 0 < (factor * cross (Change.complexify m.e v) (bar (Change.complexify m.e v))).re at bad
  rw [real,reverse_cross m.e h,mul_neg,Complex.neg_re] at bad
  exact (not_lt_of_ge (neg_nonpos.mpr le)) bad

#print axioms reverse_cross
#print axioms read_end
#print axioms column
#print axioms oriented
end Motion
end
end Bolza.Geo
