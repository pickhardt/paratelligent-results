import PeriodFinite

/-! Entrywise bounds on the larger chart before period localization. -/
namespace Bolza.PC.Wide
open Finset IntegerMajorant
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def quad (h j p q r : ℕ) : ℚ :=
  if row (idx j p q r) = h then
    |coeff j p q r| * (83/1000)^p * (172/1000)^q * (41/1000)^r
  else 0

def maj (h j n : ℕ) : ℚ := layer (quad h j) n
def part (h j : ℕ) : ℚ := ∑ n ∈ range 20, maj h j (n+1)

def eps (h j : ℕ) : ℚ :=
  if h = 0 then (if j = 0 then 42 else 165) / 10000
  else if h = 1 then (if j = 0 then 224 else 14) / 10000
  else if h = 2 then (if j = 0 then 128 else 222) / 10000
  else (if j = 0 then 820 else 377) / 10000

end Bolza.PC.Wide
