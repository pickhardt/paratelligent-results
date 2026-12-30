import NRSystem
import NOFactor
/-! Identify the character of the real quadratic differential module.
For a reversing isometry the image of i times a basis element is
minus i times its image, so the two real diagonal entries cancel. -/

namespace Klein.Stability.Symmetry.Canonical
open Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6900000
set_option maxRecDepth 32000
open Klein.Column (group)
open Tiles.Atlas
open Fano (E0)
open scoped ComplexConjugate

namespace System
variable (a : System) {g : Column.G}

theorem preserving (hg : g ∈ group) (sg : g.sign = true) :
    (∑ i, quad (a.A g) i i) = (weight true (Projective.label g) : ℂ) := by
  rw [sym2,a.inverse g hg sg]
  have e := List.all_eq_true.mp inventory g hg
  simp only [classify,sg,Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,bne_iff_ne] at e
  obtain ⟨⟨s,t⟩,d⟩ := e
  have h : square g ∈ group := Projective.times_mem _ _ hg hg
  have j : cube g ∈ group := Projective.times_mem _ _ h hg
  have sq := a.squares hg sg
  have cu := a.cubes hg sg s
  rw [or_assoc,or_assoc,or_assoc] at d
  rcases d with ⟨k,rfl⟩|⟨⟨k,n⟩,v⟩|⟨⟨⟨k,n⟩,v⟩,w⟩|⟨⟨⟨k,n⟩,v⟩,w⟩|⟨⟨⟨k,n⟩,v⟩,w⟩
  · rw [a.identity,k,map_ofNat];norm_num [weight]
  · rw [a.involution hg sg n v,k];norm_num [weight]
  · rw [a.conjugate hg h sg s w] at sq
    rw [v,a.identity] at cu
    rw [three sq (fun eq => n (a.faithful _ hg sg eq)) cu,k]
    simp +decide [weight]
  · rw [a.involution h s n v] at sq
    rw [a.conjugate hg j sg t w] at cu
    rw [four sq cu,k]
    simp +decide [weight]
  · rw [a.conjugate hg h sg s w] at sq
    rw [seven sq (fun eq => n (a.faithful _ hg sg eq))
      (fun eq => v (a.faithful _ j t (cu.symm.trans eq))),k]
    simp +decide [weight]

def realTrace (g : Column.G) :=
  ∑ i, ((quad (a.A g) i i).re + (quad (a.A g) i i *
    (if g.sign then Complex.I else -Complex.I)).im)

open ComplexColumn (item labelled)
theorem quadratic (g : G) :
    a.realTrace (item g) = weight true (Projective.cls g) + weight false (Projective.cls g) := by
  have u := Fano.orient g
  by_cases s : (item g).sign = true
  · have p := congrArg Complex.re (a.preserving (Projective.named g) s)
    rw [labelled,Complex.ofReal_re,Complex.re_sum] at p
    simp only [realTrace,s,if_true,Complex.mul_I_im,sum_add_distrib,p]
    rw [s] at u
    generalize Projective.cls g = k at *
    fin_cases k <;> simp +decide [Fano.expect,weight] at *
  · have z : (item g).sign = false := Bool.eq_false_iff.mpr s
    simp only [realTrace,z,Bool.false_eq_true,if_false,mul_neg,Complex.neg_im,Complex.mul_I_im,
      add_neg_cancel,sum_const_zero]
    rw [z] at u
    generalize Projective.cls g = k at *
    fin_cases k <;> simp +decide [Fano.expect,weight] at *

#print axioms quadratic
end System

end
end Klein.Stability.Symmetry.Canonical

