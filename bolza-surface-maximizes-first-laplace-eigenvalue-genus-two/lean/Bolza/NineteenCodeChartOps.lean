import NineteenCodeRead
import Mathlib.Tactic.NormNum

/-! Register equations obtained from the real program by kernel reduction. -/
namespace Bolza.Cub.Trace
noncomputable section
set_option maxHeartbeats 7500000
set_option maxRecDepth 50000
variable (x y : ℝ)

theorem r1 : reg x y 1 = 1 :=
  by
  have h := static (i := 1) x y (op := (.const 1000000000000000000000000000000000000000000000000000000000000)) (by rfl) (by decide)
  norm_num [value,Gauss.den] at h
  exact h

theorem r2 : reg x y 2 = 2 :=
  by
  have h := static (i := 2) x y (op := (.const 2000000000000000000000000000000000000000000000000000000000000)) (by rfl) (by decide)
  norm_num [value,Gauss.den] at h
  exact h

theorem r3 : reg x y 3 = Real.sqrt (reg x y 2) :=
  static (i := 3) x y (op := (.sqrt 2)) (by rfl) (by decide)

theorem r4 : reg x y 4 = -reg x y 1 :=
  static (i := 4) x y (op := (.neg 1)) (by rfl) (by decide)

theorem r5 : reg x y 5 = reg x y 3 + reg x y 4 :=
  static (i := 5) x y (op := (.add 3 4)) (by rfl) (by decide)

theorem r6 : reg x y 6 = Real.sqrt (reg x y 5) :=
  static (i := 6) x y (op := (.sqrt 5)) (by rfl) (by decide)

theorem r7 : reg x y 7 = -reg x y 5 :=
  static (i := 7) x y (op := (.neg 5)) (by rfl) (by decide)

theorem r8 : reg x y 8 = reg x y 1 + reg x y 7 :=
  static (i := 8) x y (op := (.add 1 7)) (by rfl) (by decide)

theorem r9 : reg x y 9 = Real.sqrt (reg x y 8) :=
  static (i := 9) x y (op := (.sqrt 8)) (by rfl) (by decide)

theorem r10 : reg x y 10 = reg x y 9 + reg x y 1 :=
  static (i := 10) x y (op := (.add 9 1)) (by rfl) (by decide)

theorem r11 : reg x y 11 = (reg x y 10)⁻¹ :=
  static (i := 11) x y (op := (.inv 10)) (by rfl) (by decide)

theorem r12 : reg x y 12 = reg x y 6 * reg x y 11 :=
  static (i := 12) x y (op := (.mul 6 11)) (by rfl) (by decide)

theorem r13 : reg x y 13 = reg x y 12 * reg x y 12 :=
  static (i := 13) x y (op := (.mul 12 12)) (by rfl) (by decide)

theorem r14 : reg x y 14 = -reg x y 13 :=
  static (i := 14) x y (op := (.neg 13)) (by rfl) (by decide)

theorem r15 : reg x y 15 = reg x y 1 + reg x y 14 :=
  static (i := 15) x y (op := (.add 1 14)) (by rfl) (by decide)

theorem r16 : reg x y 16 = reg x y 5 * reg x y 2 :=
  static (i := 16) x y (op := (.mul 5 2)) (by rfl) (by decide)

theorem r17 : reg x y 17 = reg x y 16 * reg x y 12 :=
  static (i := 17) x y (op := (.mul 16 12)) (by rfl) (by decide)

theorem r18 : reg x y 18 = (reg x y 17)⁻¹ :=
  static (i := 18) x y (op := (.inv 17)) (by rfl) (by decide)

theorem r19 : reg x y 19 = reg x y 15 * reg x y 18 :=
  static (i := 19) x y (op := (.mul 15 18)) (by rfl) (by decide)

theorem r20 : reg x y 20 = reg x y 19 * reg x y 19 :=
  static (i := 20) x y (op := (.mul 19 19)) (by rfl) (by decide)

theorem r21 : reg x y 21 = reg x y 20 + reg x y 4 :=
  static (i := 21) x y (op := (.add 20 4)) (by rfl) (by decide)

theorem r22 : reg x y 22 = Real.sqrt (reg x y 21) :=
  static (i := 22) x y (op := (.sqrt 21)) (by rfl) (by decide)

theorem r23 : reg x y 23 = reg x y 19 + reg x y 22 :=
  static (i := 23) x y (op := (.add 19 22)) (by rfl) (by decide)

theorem r24 : reg x y 24 = (reg x y 23)⁻¹ :=
  static (i := 24) x y (op := (.inv 23)) (by rfl) (by decide)

theorem r37 : reg x y 37 = 4 :=
  by
  have h := static (i := 37) x y (op := (.const 4000000000000000000000000000000000000000000000000000000000000)) (by rfl) (by decide)
  norm_num [value,Gauss.den] at h
  exact h

theorem r300 : reg x y 300 = 96 :=
  by
  have h := static (i := 300) x y (op := (.const 96000000000000000000000000000000000000000000000000000000000000)) (by rfl) (by decide)
  norm_num [value,Gauss.den] at h
  exact h

theorem r8702 : reg x y 8702 = reg x y 8701 * reg x y 24 :=
  dynamic (j := 0) x y (op := (.mul 8701 24)) (by rfl) (by decide)

theorem r8703 : reg x y 8703 = reg x y 13 * reg x y 8702 :=
  dynamic (j := 1) x y (op := (.mul 13 8702)) (by rfl) (by decide)

theorem r8704 : reg x y 8704 = reg x y 8703 * reg x y 8702 :=
  dynamic (j := 2) x y (op := (.mul 8703 8702)) (by rfl) (by decide)

theorem r8705 : reg x y 8705 = (1+reg x y 8704)⁻¹ :=
  dynamic (j := 3) x y (op := (.geom 8704)) (by rfl) (by decide)

theorem r8706 : reg x y 8706 = reg x y 8700 * reg x y 300 :=
  dynamic (j := 4) x y (op := (.mul 8700 300)) (by rfl) (by decide)

theorem r8707 : reg x y 8707 = reg x y 8706 * reg x y 24 :=
  dynamic (j := 5) x y (op := (.mul 8706 24)) (by rfl) (by decide)

theorem r8708 : reg x y 8708 = reg x y 8707 * reg x y 12 :=
  dynamic (j := 6) x y (op := (.mul 8707 12)) (by rfl) (by decide)

theorem r8709 : reg x y 8709 = reg x y 8708 * reg x y 15 :=
  dynamic (j := 7) x y (op := (.mul 8708 15)) (by rfl) (by decide)

theorem r8710 : reg x y 8710 = reg x y 8702 * reg x y 8702 :=
  dynamic (j := 8) x y (op := (.mul 8702 8702)) (by rfl) (by decide)

theorem r8711 : reg x y 8711 = -reg x y 8710 :=
  dynamic (j := 9) x y (op := (.neg 8710)) (by rfl) (by decide)

theorem r8712 : reg x y 8712 = reg x y 1 + reg x y 8711 :=
  dynamic (j := 10) x y (op := (.add 1 8711)) (by rfl) (by decide)

theorem r8713 : reg x y 8713 = reg x y 8709 * reg x y 8712 :=
  dynamic (j := 11) x y (op := (.mul 8709 8712)) (by rfl) (by decide)

theorem r8714 : reg x y 8714 = reg x y 8713 * reg x y 8705 :=
  dynamic (j := 12) x y (op := (.mul 8713 8705)) (by rfl) (by decide)

theorem r8715 : reg x y 8715 = reg x y 8714 * reg x y 8705 :=
  dynamic (j := 13) x y (op := (.mul 8714 8705)) (by rfl) (by decide)

theorem r8716 : reg x y 8716 = reg x y 8710 + reg x y 1 :=
  dynamic (j := 14) x y (op := (.add 8710 1)) (by rfl) (by decide)

theorem r8717 : reg x y 8717 = reg x y 12 * reg x y 8716 :=
  dynamic (j := 15) x y (op := (.mul 12 8716)) (by rfl) (by decide)

theorem r8718 : reg x y 8718 = reg x y 8702 * reg x y 15 :=
  dynamic (j := 16) x y (op := (.mul 8702 15)) (by rfl) (by decide)

theorem r8719 : reg x y 8719 = reg x y 8717 * reg x y 8700 :=
  dynamic (j := 17) x y (op := (.mul 8717 8700)) (by rfl) (by decide)

theorem r8720 : reg x y 8720 = reg x y 8718 * reg x y 8700 :=
  dynamic (j := 18) x y (op := (.mul 8718 8700)) (by rfl) (by decide)

theorem r8721 : reg x y 8721 = reg x y 8719 * reg x y 8705 :=
  dynamic (j := 19) x y (op := (.mul 8719 8705)) (by rfl) (by decide)

theorem r8722 : reg x y 8722 = reg x y 8720 * reg x y 8705 :=
  dynamic (j := 20) x y (op := (.mul 8720 8705)) (by rfl) (by decide)

theorem r8723 : reg x y 8723 = reg x y 8721 * reg x y 8721 :=
  dynamic (j := 21) x y (op := (.mul 8721 8721)) (by rfl) (by decide)

theorem r8724 : reg x y 8724 = reg x y 8722 * reg x y 8722 :=
  dynamic (j := 22) x y (op := (.mul 8722 8722)) (by rfl) (by decide)

theorem r8725 : reg x y 8725 = reg x y 8723 + reg x y 8724 :=
  dynamic (j := 23) x y (op := (.add 8723 8724)) (by rfl) (by decide)

theorem r8726 : reg x y 8726 = -reg x y 8725 :=
  dynamic (j := 24) x y (op := (.neg 8725)) (by rfl) (by decide)

theorem r8731 : reg x y 8731 = (1+reg x y 8726)⁻¹ :=
  dynamic (j := 29) x y (op := (.geom 8726)) (by rfl) (by decide)

theorem r8732 : reg x y 8732 = reg x y 8731 * reg x y 37 :=
  dynamic (j := 30) x y (op := (.mul 8731 37)) (by rfl) (by decide)

theorem r8733 : reg x y 8733 = reg x y 8732 * reg x y 8731 :=
  dynamic (j := 31) x y (op := (.mul 8732 8731)) (by rfl) (by decide)
end
end Bolza.Cub.Trace
