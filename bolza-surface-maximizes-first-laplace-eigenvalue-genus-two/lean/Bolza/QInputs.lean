import PInputs
import QBetti

/-! # Period input without an assumed de Rham comparison

Neither the dimension bound nor the boundary circle refers to any
spectral data. Both can be stated on the fixed compactified curve.
-/
namespace Bolza.Geo
open SmoothH1
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000

theorem PeriodFrame.reduction (a : PeriodFrame) :
    (DeRhamExact a.hom ∧ PoleLaws a.hom) ↔ (BettiBound ∧ MonicContour a.reference) := by
  constructor
  · exact fun ⟨ex,k⟩ => ⟨a.deRham_iff.mp ex,(a.pole_iff ex).mp k⟩
  · rintro ⟨b,m⟩
    exact ⟨a.deRham b,a.poleLaws (a.deRham b) m⟩

structure BettiPeriods where
  a : PeriodFrame
  bound : BettiBound
  contour : MonicContour a.reference
  H : SurfaceLaw
  eh : ClassicalEhresmann

def BettiPeriods.toContour (l : BettiPeriods) : ContourPeriods :=
  ⟨l.a,l.a.deRham l.bound,l.contour,l.H,l.eh⟩

def ContourPeriods.toBetti (l : ContourPeriods) : BettiPeriods :=
  ⟨l.a,l.a.deRham_iff.mp l.ex,l.contour,l.H,l.eh⟩

theorem BettiPeriods.available_iff :
    Nonempty BettiPeriods ↔ Nonempty ClassicalPeriods :=
  (show Nonempty BettiPeriods ↔ Nonempty ContourPeriods from
    ⟨fun ⟨l⟩ => ⟨l.toContour⟩,fun ⟨l⟩ => ⟨l.toBetti⟩⟩).trans ContourPeriods.available_iff

#print axioms PeriodFrame.reduction
#print axioms BettiPeriods.toContour
#print axioms BettiPeriods.available_iff
end
end Bolza.Geo
