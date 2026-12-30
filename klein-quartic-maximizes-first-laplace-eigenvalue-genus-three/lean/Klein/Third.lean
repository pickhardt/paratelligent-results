import Signs
namespace Signs
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def Third : List ℤ := [
  28774386457905863812645365952059,
  -8539098653340798650655000000000,
  -1720426120175000000000000000000,
  875000000000000000000000000000]

theorem Third_sign : Good Third := by
  apply sound 2
  decide +kernel
#print axioms Third_sign
end Signs
