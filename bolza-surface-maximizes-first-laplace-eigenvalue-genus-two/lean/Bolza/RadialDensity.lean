import RadialQ
import Signs
/-! Exact homogeneous certificates on 0 ≤ x ≤ 17/100. The two
polynomials have degree ten. No quadrature or subdivision is needed. -/
namespace Bolza.Radial
noncomputable section
set_option maxHeartbeats 4000000

private def lo : List ℤ := [582681016200000000000000000000, 4451892786984000000000000000000, 15277061415942240000000000000000, 31104594190265088800000000000000, 41902734558525838346000000000000, 39511848489997093943680000000000, 26886907902008422885123600000000, 13298169399030618668520800000000, 4636925431301906984995928000000, 1028245095705187522013256000000, 108439640523573093655778000000]

private theorem loBound (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 0.17) :
    0 ≤ lower x - 0.0641 * (16*0.011730) := by
  have ok := Signs.sound 0 lo (by decide +kernel) x (0.17-x) hx (sub_nonneg.mpr hu)
  have eq : Signs.ev lo x (0.17-x) = 17^10 * 10^12 * (lower x - 0.0641 * (16*0.011730)) := by
    norm_num [lo,Signs.ev,lower,upper,profile]
    ring
  rw [eq] at ok
  exact nonneg_of_mul_nonneg_right ok (by norm_num)

private def hi : List ℤ := [626003200000000000000000000, 1059932008704000000000000000000, 8299000252428790000000000000000, 28990325425914494800000000000000, 59156829779165273304000000000000, 77607202871302653858040000000000, 67810556289347503273344300000000, 39432808148283727322498824000000, 14708784114933979564028627980000, 3192928217328387065462413960000, 307400229937724529067059980000]

private theorem hiBound (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 0.17) :
    0 ≤ 0.09519 * (16*0.011729) - upper x := by
  have ok := Signs.sound 0 hi (by decide +kernel) x (0.17-x) hx (sub_nonneg.mpr hu)
  have eq : Signs.ev hi x (0.17-x) = 17^10 * 10^12 * (0.09519 * (16*0.011729) - upper x) := by
    norm_num [hi,Signs.ev,lower,upper,profile]
    ring
  rw [eq] at ok
  exact nonneg_of_mul_nonneg_right ok (by norm_num)

theorem bounds (z : ℂ) {n : ℝ} (hz : ‖z‖^2 ≤ 0.17)
    (loN : 0.011729 ≤ 3*n^2) (hiN : 3*n^2 ≤ 0.011730) :
    0.0641 ≤ density z n ∧ density z n ≤ 0.09519 := by
  have den : 0 < 48*n^2 := by linarith only [loN]
  obtain ⟨hl,hu⟩ := compare hz
  rw [density_eq,le_div_iff₀ den,div_le_iff₀ den]
  constructor
  · linarith only [hl,hiN,loBound _ (sq_nonneg _) hz]
  · linarith only [hu,loN,hiBound _ (sq_nonneg _) hz]

#print axioms bounds
end
end Bolza.Radial
