import PeriodSymRound

namespace Bolza.PC.RoundPath
noncomputable section
def outside (h : ℕ) (z : ℂ) := z^h / (R (z+1) * R (z-Complex.I) * R (z+Complex.I))
end
end Bolza.PC.RoundPath
