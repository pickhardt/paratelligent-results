import PeriodArcBasis
import PeriodArcCoordinates
import PeriodArcShift

/-! A fixed reference with no choice of cycles, integration matrix,
or cohomological rotation. Its only external ingredient is the
bilinear identity for differentials of the second kind. -/
namespace Bolza.PC.Fixed
open PeriodHodge (Cohom)
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

theorem bijective : Function.Bijective periods :=
  circle_bijective periods form (reference round_nonzero)

def readout := LinearEquiv.ofBijective periods bijective

def turn : Cohom →ₗ[ℂ] Cohom :=
  readout.symm.toLinearMap.comp (rotateValues.comp periods)

theorem turn_read (v : Cohom) : periods (turn v) = rotateValues (periods v) :=
  readout.apply_symm_apply _

theorem turn_real (v : Cohom) : turn (reflect v) = reflect (turn v) := by
  apply bijective.1
  rw [turn_read,real_periods,real_periods,rotateValues_real,turn_read]

theorem turn_natural (i : Fin 4) :
    periods (turn (form i.val)) = fun j => (circles j).pullPeriod i.val := by
  rw [turn_read,reference round_nonzero,rotateValues_column]

def baseReference (riemann : SecondKind form) : Reference where
  form := form
  scale := scale
  size := size
  zero := zero
  one := one
  cycles := circles
  periods := periods
  faithful := bijective.1
  reference := reference round_nonzero
  pull := turn
  realMap := turn_real
  natural := turn_natural
  secondKind := riemann
  circles := circles_round

#print axioms bijective
#print axioms baseReference
end
end Bolza.PC.Fixed
