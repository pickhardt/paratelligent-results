import SixteenExp
import SixteenTrial

/-! Outward enclosures for the recurrence. The endpoints are rational
witnesses. Each interval is derived from the preceding interval inside Lean. -/
namespace Bolza.Tube
open Real
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 9000

theorem m0 : 1.461688700593190377770306731347260311899 ≤ moment 0 ∧
    moment 0 ≤ 1.461688700593190377770306731347260312100 := by
  obtain ⟨a,b,c,d⟩ := hyperbolic
  have e := moment_zero
  norm_num [R] at a b c d e
  constructor <;> linarith only [a,b,c,d,e]

theorem m2 : 0.616612137388720875385548134959461646493 ≤ moment 2 ∧
    moment 2 ≤ 0.616612137388720875385548134959461647221 := by
  obtain ⟨a,b,c,d⟩ := hyperbolic
  have e := moment_step 0
  norm_num [R] at a b c d e
  constructor <;> linarith only [a,b,c,d,e,m0.1,m0.2]

theorem m4 : 0.404860533696299296045323587029818979635 ≤ moment 4 ∧
    moment 4 ≤ 0.404860533696299296045323587029818987147 := by
  obtain ⟨a,b,c,d⟩ := hyperbolic
  have e := moment_step 2
  norm_num [R] at a b c d e
  constructor <;> linarith only [a,b,c,d,e,m2.1,m2.2]

theorem m6 : 0.303450776523603591267245448210707478375 ≤ moment 6 ∧
    moment 6 ≤ 0.303450776523603591267245448210707662601 := by
  obtain ⟨a,b,c,d⟩ := hyperbolic
  have e := moment_step 4
  norm_num [R] at a b c d e
  constructor <;> linarith only [a,b,c,d,e,m4.1,m4.2]

theorem m8 : 0.243222930963104202190401225553619681821 ≤ moment 8 ∧
    moment 8 ≤ 0.243222930963104202190401225553628098814 := by
  obtain ⟨a,b,c,d⟩ := hyperbolic
  have e := moment_step 6
  norm_num [R] at a b c d e
  constructor <;> linarith only [a,b,c,d,e,m6.1,m6.2]

theorem m10 : 0.203143156085242961287552327778051831060 ≤ moment 10 ∧
    moment 10 ≤ 0.203143156085242961287552327778669846415 := by
  obtain ⟨a,b,c,d⟩ := hyperbolic
  have e := moment_step 8
  norm_num [R] at a b c d e
  constructor <;> linarith only [a,b,c,d,e,m8.1,m8.2]

theorem m12 : 0.174490103905647830997453669237252947158 ≤ moment 12 ∧
    moment 12 ≤ 0.174490103905647830997453669303806734912 := by
  obtain ⟨a,b,c,d⟩ := hyperbolic
  have e := moment_step 10
  norm_num [R] at a b c d e
  constructor <;> linarith only [a,b,c,d,e,m10.1,m10.2]

theorem m14 : 0.152963117623378464205219181776331025424 ≤ moment 14 ∧
    moment 14 ≤ 0.152963117623378464205219191658305863418 := by
  obtain ⟨a,b,c,d⟩ := hyperbolic
  have e := moment_step 12
  norm_num [R] at a b c d e
  constructor <;> linarith only [a,b,c,d,e,m12.1,m12.2]

theorem m16 : 0.136187120900776404185935159613913524337 ≤ moment 16 ∧
    moment 16 ≤ 0.136187120900776404185937094496267093184 := by
  obtain ⟨a,b,c,d⟩ := hyperbolic
  have e := moment_step 14
  norm_num [R] at a b c d e
  constructor <;> linarith only [a,b,c,d,e,m14.1,m14.2]

theorem m18 : 0.122740300218080996585247816213204260347 ≤ moment 18 ∧
    moment 18 ≤ 0.122740300218080996585730847841395737404 := by
  obtain ⟨a,b,c,d⟩ := hyperbolic
  have e := moment_step 16
  norm_num [R] at a b c d e
  constructor <;> linarith only [a,b,c,d,e,m16.1,m16.2]

theorem m20 : 0.111718256801330040624904207526900781637 ≤ moment 20 ∧
    moment 20 ≤ 0.111718256801330040774651418902330235848 := by
  obtain ⟨a,b,c,d⟩ := hyperbolic
  have e := moment_step 18
  norm_num [R] at a b c d e
  constructor <;> linarith only [a,b,c,d,e,m18.1,m18.2]

theorem mean_box :
    0.31144016584221 ≤ (∫ x in (0:ℝ)..1, poly x * weight x) ∧
    (∫ x in (0:ℝ)..1, poly x * weight x) ≤ 0.31144016584222 := by
  rw [trial_mean]
  constructor <;> linarith only [m2.1, m2.2, m4.1, m4.2, m6.1, m6.2, m8.1, m8.2, m10.1, m10.2, m12.1, m12.2, m14.1, m14.2, m16.1, m16.2, m18.1, m18.2, m20.1, m20.2]

theorem mass_box :
    0.08698080222155 ≤ (∫ x in (0:ℝ)..1, poly x^2 * weight x) ∧
    (∫ x in (0:ℝ)..1, poly x^2 * weight x) ≤ 0.08698080222156 := by
  rw [trial_mass]
  constructor <;> linarith only [m2.1, m2.2, m4.1, m4.2, m6.1, m6.2, m8.1, m8.2, m10.1, m10.2, m12.1, m12.2, m14.1, m14.2, m16.1, m16.2, m18.1, m18.2, m20.1, m20.2]

theorem energy_box :
    0.19407919115898 ≤ (∫ x in (0:ℝ)..1, slope x^2 * weight x) ∧
    (∫ x in (0:ℝ)..1, slope x^2 * weight x) ≤ 0.19407919115899 := by
  rw [trial_energy]
  constructor <;> linarith only [m2.1, m2.2, m4.1, m4.2, m6.1, m6.2, m8.1, m8.2, m10.1, m10.2, m12.1, m12.2, m14.1, m14.2, m16.1, m16.2, m18.1, m18.2, m20.1, m20.2]

#print axioms energy_box
end
end Bolza.Tube
