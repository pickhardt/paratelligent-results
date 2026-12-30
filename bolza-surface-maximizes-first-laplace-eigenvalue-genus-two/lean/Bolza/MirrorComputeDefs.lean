import MirrorComputeSeries
import MirrorComputeKernel
import RadialRecurrence

/-! Local literals for the nine channels. The block membership and
eigenparameters are checked against Radial.Family by the majorant proof. -/
namespace Bolza.Mirror
open Radial

namespace Literal
abbrev Block := List (ℕ × ℤ)
def lT : ℤ := 38388872588421893527993078

def T3 : Block :=
  [(0, 23453289492496308515336065),
   (8, 186162621129835377833826060),
   (16, 15974849688987490616146083),
   (24, 105201512453513827114525700),
   (32, 63900037048971701278850434),
   (40, -54977289300139336501301809)]

def T1 : Block :=
  [(2, -110803667337772455245584930),
   (6, -100259804554646746609611990),
   (10, 64936452786358292594877496),
   (14, -89055079085024624779013717),
   (18, 19950935853037836197233672),
   (22, 103361106659452074072398230),
   (26, -46147327864187112322505668),
   (30, -70699989120028370632068148),
   (34, -110338993666250805587149460),
   (38, -16700823290710459013903765)]

def lU : ℤ := 53536013411889699167003161

def U01 : Block :=
  [(1, 56438352671551635063091737),
   (7, -74164892578343355140698538),
   (9, -28216633022388331933684087),
   (15, -76761219009206646898030363),
   (17, 53578516617856696650170663),
   (23, -64454540828482477726238652),
   (25, 109077312157806227107543320),
   (31, 42889804239511491855725149),
   (33, 11230803450891797804924313),
   (39, 25320579652513009571178991)]

def U23 : Block :=
  [(3, 61636285723196820832503694),
   (5, -118536846875555036796941770),
   (11, 102400440520143276424420980),
   (13, 41525219474628119092070644),
   (19, -96438606150917294092279918),
   (21, -31794500625099701589442395),
   (27, 16422311385112174921853292),
   (29, -49929829229431604566478027),
   (35, -2178184964298571738997750),
   (37, -12340829584397366722808179)]

def lE : ℤ := 82495548152006576577748647

def E1 : Block :=
  [(0, 60428621136419693179133142),
   (8, -826556197764286363803667900),
   (16, 1391265867655258667206588600),
   (24, 391684883820478235484939100),
   (32, 537952491738066781521747660),
   (40, 67034386407366634383573056)]

def E2 : Block :=
  [(4, 974399010168877577036670040),
   (12, 389736415605668331952663290),
   (20, 976466597265630836954673080),
   (28, -68019234478122638125613656),
   (36, -1135874257541820189098676900)]

def channels : List (Int × Option Nat × Block) :=
  [(lT,none,T1),(lT,some 2,T1),(lT,none,T3),
   (lU,none,U01),(lU,some 1,U01),(lU,none,U23),(lU,some 3,U23),
   (lE,none,E1),(lE,none,E2)]
end Literal

def coefficientsB (l : Int) (a : Nat × Int) : Nat × Vec I :=
  (a.1, tab 25 fun n =>
    let t := state l a.1 a.2 n
    I.rat t.curr t.den.toNat)

def input (i : Nat) : Int × Option Nat × Literal.Block :=
  Literal.channels[i]?.getD (0,none,[])

def inputB : Vec ChanB :=
  tab 9 fun i => ((input i).2.1, (input i).2.2.map (coefficientsB (input i).1))

end Bolza.Mirror

/-! Exact complex coefficients for the nine real channels. The exponents
of z and its conjugate are n+m and n, in either order. The second term
of the real part is the conjugate transpose of the first. -/
namespace Bolza.Mirror
open Radial Finset

noncomputable section

def phase (r : Option ℕ) (m : ℕ) : ℂ :=
  match r with
  | none => 1
  | some q => if m%8 = q then -Complex.I else Complex.I

def factor (j : ℕ) (lam : ℤ) (r : Option ℕ) (n k : ℕ) (a : ℕ × ℤ) : ℂ :=
  ((coeff lam a.1 a.2 n / 2 : ℝ) : ℂ) * phase r a.1 * power j (n+a.1) k

def stage (j i k n : ℕ) : ℂ :=
  let b := input i
  (b.2.2.map (factor j b.1 b.2.1 n k)).sum

def initial (j i k l : ℕ) : ℂ :=
  ∑ n ∈ range 25, stage j i k n * star (power j n l)

def hermitian (j i k l : ℕ) : ℂ :=
  initial j i k l + star (initial j i l k)

def ct : ℂ := (((Real.sqrt 6 + Real.sqrt 2)/4 : ℝ) : ℂ)
def st : ℂ := (((Real.sqrt 6 - Real.sqrt 2)/4 : ℝ) : ℂ)
def third : ℂ := ((Real.sqrt 3/2 : ℝ) : ℂ)
def half : ℂ := ((1/2 : ℝ) : ℂ)

def rotated (f : ℕ → ℂ) : ℕ → ℂ
  | 0 => -f 2
  | 1 => f 1
  | 2 => -f 0
  | 3 => ct * f 3 + st * f 5
  | 4 => st * f 4 + ct * f 6
  | 5 => st * f 3 - ct * f 5
  | 6 => ct * f 4 - st * f 6
  | 7 => -(half * f 7) + third * f 8
  | _ => third * f 7 + half * f 8

/-- The second chart interchanges Taylor indices under reflection. -/
def D (j i k l : ℕ) : ℂ :=
  let u := rotated (fun a => hermitian j a l k) i
  hermitian j i k l - (if (k+l)%2 = 0 then u else -u)

def valueCost (j i : ℕ) : ℝ :=
  ∑ k ∈ range 56, ∑ l ∈ range 56, ‖D j i k l‖ * radius j ^ (k+l)

def slopeCost (j i : ℕ) : ℝ :=
  ∑ k ∈ range 56, ∑ l ∈ range 56,
    ((k+l : ℕ) : ℝ) * ‖D j i k l‖ * radius j ^ (k+l-1)

def Caps (j start len a b : ℕ) : Prop :=
  (∑ q ∈ range len, valueCost j (start+q)) ≤ (a : ℝ)/10^12 - 4/10^18 ∧
  (∑ q ∈ range len, slopeCost j (start+q)) ≤ (b : ℝ)/10^12 - 4/10^18

end
end Bolza.Mirror
/-! Soundness of the sparse coefficient computation and both weighted
norm tests. No numerical assertions about individual cells are inputs. -/
namespace Bolza.Mirror
open Radial Finset
noncomputable section
set_option maxHeartbeats 2000000

theorem coeff_has (lam : ℤ) (a : ℕ × ℤ) (n : ℕ) :
    ((coefficientsB lam a).2.get n).Has (coeff lam a.1 a.2 n) := by
  have pos : 0 ≤ (state lam a.1 a.2 n).den := by
    exact_mod_cast (denPos lam a.1 a.2 n).le
  simp only [coefficientsB,tab_get,coeff]
  have t := I.rat_has (state lam a.1 a.2 n).curr (state lam a.1 a.2 n).den.toNat
  convert t using 2
  exact_mod_cast (Int.toNat_of_nonneg pos).symm

theorem phase_has (r : Option ℕ) (m : ℕ) :
    (phaseB r m).Has (phase r m) := by
  cases r with
  | none => exact C.one_has
  | some q =>
    simp only [phaseB, phase]
    split
    · exact C.imag_has.neg
    · exact C.imag_has

theorem factor_has (j : ℕ) (lam : ℤ) (r : Option ℕ) (n k : ℕ) (a : ℕ × ℤ) :
    (factorB r (powersB j) n k (coefficientsB lam a)).Has (factor j lam r n k a) :=
  (((coeff_has lam a n).half.ofI).mul (phase_has r a.1)).mul (powers_has j (n+a.1) k)

theorem foldC {α : Type} {f : α → C} {g : α → ℂ}
    (l : List α) (h : ∀ a, (f a).Has (g a)) :
    ((l.map f).foldr (· + ·) 0).Has ((l.map g).sum) := by
  induction l with
  | nil => exact C.zero_has
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,List.foldr_cons]
    exact (h a).add ih

theorem stage_has (j i k n : ℕ) :
    (((stageB (powersB j) (inputB.get i)).get k).get n).Has (stage j i k n) := by
  simp only [stageB,stage,inputB,tab_get,List.map_map,Function.comp_def]
  exact foldC _ (factor_has j _ _ n k)

theorem initial_has (j i k l : ℕ) :
    (((initialB (powersB j) (inputB.get i)).get k).get l).Has (initial j i k l) := by
  simp only [initialB,tab_get,initial]
  exact totalC 25 fun n => (stage_has j i k n).mul (powers_has j n l).conj

theorem hermitian_has (j i k l : ℕ) :
    (hermitianB (initialB (powersB j) (inputB.get i)) k l).Has (hermitian j i k l) :=
  (initial_has j i k l).add (initial_has j i l k).conj

theorem ct_has : ctB.Has ct := by
  have a : (I.rat 6 1).Has 6 := by simpa using I.rat_has 6 1
  have b : (I.rat 2 1).Has 2 := by simpa using I.rat_has 2 1
  apply C.ofI_has
  convert (a.sqrt.add b.sqrt).divNat 4 (by decide) using 1

theorem st_has : stB.Has st := by
  have a : (I.rat 6 1).Has 6 := by simpa using I.rat_has 6 1
  have b : (I.rat 2 1).Has 2 := by simpa using I.rat_has 2 1
  apply C.ofI_has
  convert (a.sqrt.sub b.sqrt).divNat 4 (by decide) using 1

theorem third_has : thirdB.Has third := by
  have a : (I.rat 3 1).Has 3 := by simpa using I.rat_has 3 1
  exact a.sqrt.half.ofI

theorem half_has : halfB.Has half := by
  have a : (I.rat 1 2).Has (1/2) := by simpa using I.rat_has 1 2
  exact a.ofI

theorem rotated_has {f : ℕ → C} {g : ℕ → ℂ} (h : ∀ a, (f a).Has (g a)) :
    ∀ i, (rotB f i).Has (rotated g i)
  | 0 => (h 2).neg
  | 1 => h 1
  | 2 => (h 0).neg
  | 3 => (ct_has.mul (h 3)).add (st_has.mul (h 5))
  | 4 => (st_has.mul (h 4)).add (ct_has.mul (h 6))
  | 5 => (st_has.mul (h 3)).sub (ct_has.mul (h 5))
  | 6 => (ct_has.mul (h 4)).sub (st_has.mul (h 6))
  | 7 => (half_has.mul (h 7)).neg.add (third_has.mul (h 8))
  | _+8 => (third_has.mul (h 7)).add (half_has.mul (h 8))

def storeB (j : ℕ) := tab 9 fun i => initialB (powersB j) (inputB.get i)

theorem discrepancy_has (j i k l : ℕ) :
    (diffB (storeB j) i k l).Has (D j i k l) := by
  simp only [storeB,diffB,tab_get,D]
  apply (hermitian_has j i k l).sub
  have h := rotated_has (fun a => hermitian_has j a l k) i
  split
  · exact h
  · exact h.neg

def BudgetAt (p : BudgetB) (x y : ℝ) : Prop := p.1.Has x ∧ p.2.Has y

theorem both_has {f : ℕ → BudgetB} {x y : ℕ → ℝ} (n : ℕ)
    (h : ∀ i, BudgetAt (f i) (x i) (y i)) :
    BudgetAt (bothB f n) (∑ i ∈ range n, x i) (∑ i ∈ range n, y i) := by
  induction n with
  | zero =>
    rw [sum_range_zero,sum_range_zero]
    exact ⟨I.zero_has,I.zero_has⟩
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ]
    exact ⟨ih.1.add (h n).1,ih.2.add (h n).2⟩

theorem term_has (j i k l : ℕ) :
    BudgetAt (termB (tab 112 (powI (radiusB j))) (storeB j) i k l)
      (‖D j i k l‖ * radius j ^ (k+l))
      (((k+l:ℕ) : ℝ) * ‖D j i k l‖ * radius j ^ (k+l-1)) := by
  simp only [termB,tab_get]
  have b := (discrepancy_has j i k l).bound
  have t : (I.ofInt (k+l)).Has ((k+l:ℕ) : ℝ) := by
    simpa using I.ofInt_has ((k:ℤ)+l)
  exact ⟨b.mul (powI_has (radius_has j) (k+l)),
    ((t.mul b).mul (powI_has (radius_has j) (k+l-1)))⟩

theorem channel_has (j i : ℕ) :
    BudgetAt ((channelsB j inputB).get i) (valueCost j i) (slopeCost j i) := by
  simp only [channelsB,tab_get,valueCost,slopeCost]
  apply both_has
  intro k
  exact both_has _ (term_has j i k)

theorem family_has (j start len : ℕ) :
    BudgetAt (familyB (channelsB j inputB) start len)
      (∑ q ∈ range len, valueCost j (start+q))
      (∑ q ∈ range len, slopeCost j (start+q)) :=
  both_has len (fun q => channel_has j (start+q))

theorem cap_has (a : ℕ) : (I.rat (a*1000000-4) (10^18)).Has
    ((a:ℝ)/10^12 - 4/10^18) := by
  convert I.rat_has (a*1000000-4) (10^18) using 1
  push_cast
  ring

theorem cap_sound (j start len a b : ℕ)
    (h : capB a b (familyB (channelsB j inputB) start len) = true) :
    Caps j start len a b := by
  obtain ⟨p,q⟩ := (Bool.and_eq_true _ _).mp h
  have u := family_has j start len
  exact ⟨u.1.le (cap_has a) p,u.2.le (cap_has b) q⟩

theorem disk_sound (j : ℕ) (h : checkDisk inputB j = true) :
    Caps j 0 3 4 210 ∧ Caps j 3 4 10 600 ∧ Caps j 7 2 10 600 := by
  simp only [checkDisk,Bool.and_eq_true] at h
  exact ⟨cap_sound _ _ _ _ _ h.1.1,cap_sound _ _ _ _ _ h.1.2,cap_sound _ _ _ _ _ h.2⟩

#print axioms disk_sound
end
end Bolza.Mirror
