import NineteenCodeRead
import Mathlib.Tactic.NormNum

/-! Register equations obtained from the real program by kernel reduction. -/
namespace Bolza.Cub.Trace
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 50000
variable (x y : ℝ)

theorem r12185 : reg x y 12185 = reg x y 10033 * reg x y 10033 :=
  dynamic (j := 3483) x y (op := (.mul 10033 10033)) (by rfl) (by decide)

theorem r12186 : reg x y 12186 = reg x y 10244 * reg x y 10244 :=
  dynamic (j := 3484) x y (op := (.mul 10244 10244)) (by rfl) (by decide)

theorem r12187 : reg x y 12187 = reg x y 12185 + reg x y 12186 :=
  dynamic (j := 3485) x y (op := (.add 12185 12186)) (by rfl) (by decide)

theorem r12188 : reg x y 12188 = reg x y 10836 * reg x y 10836 :=
  dynamic (j := 3486) x y (op := (.mul 10836 10836)) (by rfl) (by decide)

theorem r12189 : reg x y 12189 = reg x y 12187 + reg x y 12188 :=
  dynamic (j := 3487) x y (op := (.add 12187 12188)) (by rfl) (by decide)

theorem r12315 : reg x y 12315 = reg x y 12189 * reg x y 8733 :=
  dynamic (j := 3613) x y (op := (.mul 12189 8733)) (by rfl) (by decide)

theorem r12839 : reg x y 12839 = reg x y 12837 * reg x y 12837 :=
  dynamic (j := 4137) x y (op := (.mul 12837 12837)) (by rfl) (by decide)

theorem r12840 : reg x y 12840 = reg x y 12838 * reg x y 12838 :=
  dynamic (j := 4138) x y (op := (.mul 12838 12838)) (by rfl) (by decide)

theorem r12841 : reg x y 12841 = reg x y 12839 + reg x y 12840 :=
  dynamic (j := 4139) x y (op := (.add 12839 12840)) (by rfl) (by decide)

theorem r13365 : reg x y 13365 = reg x y 13363 * reg x y 13363 :=
  dynamic (j := 4663) x y (op := (.mul 13363 13363)) (by rfl) (by decide)

theorem r13366 : reg x y 13366 = reg x y 13364 * reg x y 13364 :=
  dynamic (j := 4664) x y (op := (.mul 13364 13364)) (by rfl) (by decide)

theorem r13367 : reg x y 13367 = reg x y 13365 + reg x y 13366 :=
  dynamic (j := 4665) x y (op := (.add 13365 13366)) (by rfl) (by decide)

theorem r13368 : reg x y 13368 = reg x y 12841 + reg x y 13367 :=
  dynamic (j := 4666) x y (op := (.add 12841 13367)) (by rfl) (by decide)

theorem r13369 : reg x y 13369 = reg x y 13368 * reg x y 8733 :=
  dynamic (j := 4667) x y (op := (.mul 13368 8733)) (by rfl) (by decide)

theorem r13370 : reg x y 13370 = reg x y 11469 * reg x y 11469 :=
  dynamic (j := 4668) x y (op := (.mul 11469 11469)) (by rfl) (by decide)

theorem r13371 : reg x y 13371 = reg x y 12009 * reg x y 12009 :=
  dynamic (j := 4669) x y (op := (.mul 12009 12009)) (by rfl) (by decide)

theorem r13372 : reg x y 13372 = reg x y 13370 + reg x y 13371 :=
  dynamic (j := 4670) x y (op := (.add 13370 13371)) (by rfl) (by decide)

theorem r13373 : reg x y 13373 = reg x y 13372 * reg x y 8733 :=
  dynamic (j := 4671) x y (op := (.mul 13372 8733)) (by rfl) (by decide)

theorem r13390 : reg x y 13390 = reg x y 8715 * reg x y 12315 :=
  dynamic (j := 4688) x y (op := (.mul 8715 12315)) (by rfl) (by decide)

theorem r13392 : reg x y 13392 = reg x y 8715 * reg x y 13369 :=
  dynamic (j := 4690) x y (op := (.mul 8715 13369)) (by rfl) (by decide)

theorem r13393 : reg x y 13393 = reg x y 8715 * reg x y 13373 :=
  dynamic (j := 4691) x y (op := (.mul 8715 13373)) (by rfl) (by decide)

theorem r13400 : reg x y 13400 = reg x y 8715 * reg x y 8733 :=
  dynamic (j := 4698) x y (op := (.mul 8715 8733)) (by rfl) (by decide)
end
end Bolza.Cub.Trace
