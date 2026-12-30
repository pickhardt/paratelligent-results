import NineteenCodeFragment
import Mathlib.Tactic.NormNum

/-! Each equality refers to a register in the final state of the actual program. -/
namespace Bolza.Cub.Trace
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 50000
variable (x y : ℝ)

theorem r25 : reg x y 25 = 1/2 :=
  by
  have h := static (i := 25) x y (op := (.const 500000000000000000000000000000000000000000000000000000000000)) (by rfl) (by decide)
  norm_num [value,Gauss.den] at h
  exact h

theorem r26 : reg x y 26 = 3 :=
  by
  have h := static (i := 26) x y (op := (.const 3000000000000000000000000000000000000000000000000000000000000)) (by rfl) (by decide)
  norm_num [value,Gauss.den] at h
  exact h

theorem r27 : reg x y 27 = (reg x y 26)⁻¹ :=
  static (i := 27) x y (op := (.inv 26)) (by rfl) (by decide)

theorem r28 : reg x y 28 = Real.sqrt (reg x y 26) :=
  static (i := 28) x y (op := (.sqrt 26)) (by rfl) (by decide)

theorem r12164 : reg x y 12164 = -reg x y 12107 :=
  dynamic (j := 3462) x y (op := (.neg 12107))
    (extract (j:=0) moments_read (by decide) (by rfl)) (by decide)

theorem r12165 : reg x y 12165 = reg x y 12106 * reg x y 8730 :=
  dynamic (j := 3463) x y (op := (.mul 12106 8730))
    (extract (j:=1) moments_read (by decide) (by rfl)) (by decide)

theorem r12166 : reg x y 12166 = reg x y 12164 * reg x y 8730 :=
  dynamic (j := 3464) x y (op := (.mul 12164 8730))
    (extract (j:=2) moments_read (by decide) (by rfl)) (by decide)

theorem r12167 : reg x y 12167 = -reg x y 12145 :=
  dynamic (j := 3465) x y (op := (.neg 12145))
    (extract (j:=3) moments_read (by decide) (by rfl)) (by decide)

theorem r12168 : reg x y 12168 = reg x y 12144 * reg x y 8730 :=
  dynamic (j := 3466) x y (op := (.mul 12144 8730))
    (extract (j:=4) moments_read (by decide) (by rfl)) (by decide)

theorem r12169 : reg x y 12169 = reg x y 12167 * reg x y 8730 :=
  dynamic (j := 3467) x y (op := (.mul 12167 8730))
    (extract (j:=5) moments_read (by decide) (by rfl)) (by decide)

theorem r12170 : reg x y 12170 = -reg x y 12163 :=
  dynamic (j := 3468) x y (op := (.neg 12163))
    (extract (j:=6) moments_read (by decide) (by rfl)) (by decide)

theorem r12171 : reg x y 12171 = reg x y 12162 * reg x y 8730 :=
  dynamic (j := 3469) x y (op := (.mul 12162 8730))
    (extract (j:=7) moments_read (by decide) (by rfl)) (by decide)

theorem r12172 : reg x y 12172 = reg x y 12170 * reg x y 8730 :=
  dynamic (j := 3470) x y (op := (.mul 12170 8730))
    (extract (j:=8) moments_read (by decide) (by rfl)) (by decide)

theorem r12173 : reg x y 12173 = reg x y 12165 * reg x y 12165 :=
  dynamic (j := 3471) x y (op := (.mul 12165 12165))
    (extract (j:=9) moments_read (by decide) (by rfl)) (by decide)

theorem r12174 : reg x y 12174 = reg x y 12166 * reg x y 12166 :=
  dynamic (j := 3472) x y (op := (.mul 12166 12166))
    (extract (j:=10) moments_read (by decide) (by rfl)) (by decide)

theorem r12175 : reg x y 12175 = reg x y 12173 + reg x y 12174 :=
  dynamic (j := 3473) x y (op := (.add 12173 12174))
    (extract (j:=11) moments_read (by decide) (by rfl)) (by decide)

theorem r12176 : reg x y 12176 = reg x y 12168 * reg x y 12168 :=
  dynamic (j := 3474) x y (op := (.mul 12168 12168))
    (extract (j:=12) moments_read (by decide) (by rfl)) (by decide)

theorem r12177 : reg x y 12177 = reg x y 12169 * reg x y 12169 :=
  dynamic (j := 3475) x y (op := (.mul 12169 12169))
    (extract (j:=13) moments_read (by decide) (by rfl)) (by decide)

theorem r12178 : reg x y 12178 = reg x y 12176 + reg x y 12177 :=
  dynamic (j := 3476) x y (op := (.add 12176 12177))
    (extract (j:=14) moments_read (by decide) (by rfl)) (by decide)

theorem r12179 : reg x y 12179 = reg x y 12175 + reg x y 12178 :=
  dynamic (j := 3477) x y (op := (.add 12175 12178))
    (extract (j:=15) moments_read (by decide) (by rfl)) (by decide)

theorem r12180 : reg x y 12180 = reg x y 12171 * reg x y 12171 :=
  dynamic (j := 3478) x y (op := (.mul 12171 12171))
    (extract (j:=16) moments_read (by decide) (by rfl)) (by decide)

theorem r12181 : reg x y 12181 = reg x y 12172 * reg x y 12172 :=
  dynamic (j := 3479) x y (op := (.mul 12172 12172))
    (extract (j:=17) moments_read (by decide) (by rfl)) (by decide)

theorem r12182 : reg x y 12182 = reg x y 12180 + reg x y 12181 :=
  dynamic (j := 3480) x y (op := (.add 12180 12181))
    (extract (j:=18) moments_read (by decide) (by rfl)) (by decide)

theorem r12183 : reg x y 12183 = reg x y 12179 + reg x y 12182 :=
  dynamic (j := 3481) x y (op := (.add 12179 12182))
    (extract (j:=19) moments_read (by decide) (by rfl)) (by decide)

theorem r12184 : reg x y 12184 = reg x y 12183 * reg x y 27 :=
  dynamic (j := 3482) x y (op := (.mul 12183 27))
    (extract (j:=20) moments_read (by decide) (by rfl)) (by decide)

theorem r12190 : reg x y 12190 = reg x y 10091 * reg x y 10091 :=
  dynamic (j := 3488) x y (op := (.mul 10091 10091))
    (extract (j:=26) moments_read (by decide) (by rfl)) (by decide)

theorem r12191 : reg x y 12191 = reg x y 10092 * reg x y 10092 :=
  dynamic (j := 3489) x y (op := (.mul 10092 10092))
    (extract (j:=27) moments_read (by decide) (by rfl)) (by decide)

theorem r12192 : reg x y 12192 = reg x y 12190 + reg x y 12191 :=
  dynamic (j := 3490) x y (op := (.add 12190 12191))
    (extract (j:=28) moments_read (by decide) (by rfl)) (by decide)

theorem r12193 : reg x y 12193 = reg x y 10253 * reg x y 10253 :=
  dynamic (j := 3491) x y (op := (.mul 10253 10253))
    (extract (j:=29) moments_read (by decide) (by rfl)) (by decide)

theorem r12194 : reg x y 12194 = reg x y 10254 * reg x y 10254 :=
  dynamic (j := 3492) x y (op := (.mul 10254 10254))
    (extract (j:=30) moments_read (by decide) (by rfl)) (by decide)

theorem r12195 : reg x y 12195 = reg x y 12193 + reg x y 12194 :=
  dynamic (j := 3493) x y (op := (.add 12193 12194))
    (extract (j:=31) moments_read (by decide) (by rfl)) (by decide)

theorem r12196 : reg x y 12196 = reg x y 12192 + reg x y 12195 :=
  dynamic (j := 3494) x y (op := (.add 12192 12195))
    (extract (j:=32) moments_read (by decide) (by rfl)) (by decide)

theorem r12197 : reg x y 12197 = reg x y 10894 * reg x y 10894 :=
  dynamic (j := 3495) x y (op := (.mul 10894 10894))
    (extract (j:=33) moments_read (by decide) (by rfl)) (by decide)

theorem r12198 : reg x y 12198 = reg x y 10895 * reg x y 10895 :=
  dynamic (j := 3496) x y (op := (.mul 10895 10895))
    (extract (j:=34) moments_read (by decide) (by rfl)) (by decide)

theorem r12199 : reg x y 12199 = reg x y 12197 + reg x y 12198 :=
  dynamic (j := 3497) x y (op := (.add 12197 12198))
    (extract (j:=35) moments_read (by decide) (by rfl)) (by decide)

theorem r12200 : reg x y 12200 = reg x y 12196 + reg x y 12199 :=
  dynamic (j := 3498) x y (op := (.add 12196 12199))
    (extract (j:=36) moments_read (by decide) (by rfl)) (by decide)

theorem r12201 : reg x y 12201 = reg x y 12200 * reg x y 37 :=
  dynamic (j := 3499) x y (op := (.mul 12200 37))
    (extract (j:=37) moments_read (by decide) (by rfl)) (by decide)

theorem r12202 : reg x y 12202 = reg x y 12171 * reg x y 10091 :=
  dynamic (j := 3500) x y (op := (.mul 12171 10091))
    (extract (j:=38) moments_read (by decide) (by rfl)) (by decide)

theorem r12203 : reg x y 12203 = reg x y 12172 * reg x y 10092 :=
  dynamic (j := 3501) x y (op := (.mul 12172 10092))
    (extract (j:=39) moments_read (by decide) (by rfl)) (by decide)

theorem r12204 : reg x y 12204 = -reg x y 12203 :=
  dynamic (j := 3502) x y (op := (.neg 12203))
    (extract (j:=40) moments_read (by decide) (by rfl)) (by decide)

theorem r12205 : reg x y 12205 = reg x y 12202 + reg x y 12204 :=
  dynamic (j := 3503) x y (op := (.add 12202 12204))
    (extract (j:=41) moments_read (by decide) (by rfl)) (by decide)

theorem r12206 : reg x y 12206 = reg x y 12172 * reg x y 10091 :=
  dynamic (j := 3504) x y (op := (.mul 12172 10091))
    (extract (j:=42) moments_read (by decide) (by rfl)) (by decide)

theorem r12207 : reg x y 12207 = reg x y 12171 * reg x y 10092 :=
  dynamic (j := 3505) x y (op := (.mul 12171 10092))
    (extract (j:=43) moments_read (by decide) (by rfl)) (by decide)

theorem r12208 : reg x y 12208 = reg x y 12206 + reg x y 12207 :=
  dynamic (j := 3506) x y (op := (.add 12206 12207))
    (extract (j:=44) moments_read (by decide) (by rfl)) (by decide)

theorem r12209 : reg x y 12209 = reg x y 12205 * reg x y 10253 :=
  dynamic (j := 3507) x y (op := (.mul 12205 10253))
    (extract (j:=45) moments_read (by decide) (by rfl)) (by decide)

theorem r12210 : reg x y 12210 = reg x y 12208 * reg x y 10254 :=
  dynamic (j := 3508) x y (op := (.mul 12208 10254))
    (extract (j:=46) moments_read (by decide) (by rfl)) (by decide)

theorem r12211 : reg x y 12211 = -reg x y 12210 :=
  dynamic (j := 3509) x y (op := (.neg 12210))
    (extract (j:=47) moments_read (by decide) (by rfl)) (by decide)

theorem r12212 : reg x y 12212 = reg x y 12209 + reg x y 12211 :=
  dynamic (j := 3510) x y (op := (.add 12209 12211))
    (extract (j:=48) moments_read (by decide) (by rfl)) (by decide)

theorem r12213 : reg x y 12213 = reg x y 12208 * reg x y 10253 :=
  dynamic (j := 3511) x y (op := (.mul 12208 10253))
    (extract (j:=49) moments_read (by decide) (by rfl)) (by decide)

theorem r12214 : reg x y 12214 = reg x y 12205 * reg x y 10254 :=
  dynamic (j := 3512) x y (op := (.mul 12205 10254))
    (extract (j:=50) moments_read (by decide) (by rfl)) (by decide)

theorem r12215 : reg x y 12215 = reg x y 12213 + reg x y 12214 :=
  dynamic (j := 3513) x y (op := (.add 12213 12214))
    (extract (j:=51) moments_read (by decide) (by rfl)) (by decide)

theorem r12216 : reg x y 12216 = reg x y 12165 * reg x y 10253 :=
  dynamic (j := 3514) x y (op := (.mul 12165 10253))
    (extract (j:=52) moments_read (by decide) (by rfl)) (by decide)

theorem r12217 : reg x y 12217 = reg x y 12166 * reg x y 10254 :=
  dynamic (j := 3515) x y (op := (.mul 12166 10254))
    (extract (j:=53) moments_read (by decide) (by rfl)) (by decide)

theorem r12218 : reg x y 12218 = -reg x y 12217 :=
  dynamic (j := 3516) x y (op := (.neg 12217))
    (extract (j:=54) moments_read (by decide) (by rfl)) (by decide)

theorem r12219 : reg x y 12219 = reg x y 12216 + reg x y 12218 :=
  dynamic (j := 3517) x y (op := (.add 12216 12218))
    (extract (j:=55) moments_read (by decide) (by rfl)) (by decide)

theorem r12220 : reg x y 12220 = reg x y 12166 * reg x y 10253 :=
  dynamic (j := 3518) x y (op := (.mul 12166 10253))
    (extract (j:=56) moments_read (by decide) (by rfl)) (by decide)

theorem r12221 : reg x y 12221 = reg x y 12165 * reg x y 10254 :=
  dynamic (j := 3519) x y (op := (.mul 12165 10254))
    (extract (j:=57) moments_read (by decide) (by rfl)) (by decide)

theorem r12222 : reg x y 12222 = reg x y 12220 + reg x y 12221 :=
  dynamic (j := 3520) x y (op := (.add 12220 12221))
    (extract (j:=58) moments_read (by decide) (by rfl)) (by decide)

theorem r12223 : reg x y 12223 = reg x y 12219 * reg x y 10894 :=
  dynamic (j := 3521) x y (op := (.mul 12219 10894))
    (extract (j:=59) moments_read (by decide) (by rfl)) (by decide)

theorem r12224 : reg x y 12224 = reg x y 12222 * reg x y 10895 :=
  dynamic (j := 3522) x y (op := (.mul 12222 10895))
    (extract (j:=60) moments_read (by decide) (by rfl)) (by decide)

theorem r12225 : reg x y 12225 = -reg x y 12224 :=
  dynamic (j := 3523) x y (op := (.neg 12224))
    (extract (j:=61) moments_read (by decide) (by rfl)) (by decide)

theorem r12226 : reg x y 12226 = reg x y 12223 + reg x y 12225 :=
  dynamic (j := 3524) x y (op := (.add 12223 12225))
    (extract (j:=62) moments_read (by decide) (by rfl)) (by decide)

theorem r12227 : reg x y 12227 = reg x y 12222 * reg x y 10894 :=
  dynamic (j := 3525) x y (op := (.mul 12222 10894))
    (extract (j:=63) moments_read (by decide) (by rfl)) (by decide)

theorem r12228 : reg x y 12228 = reg x y 12219 * reg x y 10895 :=
  dynamic (j := 3526) x y (op := (.mul 12219 10895))
    (extract (j:=64) moments_read (by decide) (by rfl)) (by decide)

theorem r12229 : reg x y 12229 = reg x y 12227 + reg x y 12228 :=
  dynamic (j := 3527) x y (op := (.add 12227 12228))
    (extract (j:=65) moments_read (by decide) (by rfl)) (by decide)

theorem r12230 : reg x y 12230 = reg x y 12212 + reg x y 12226 :=
  dynamic (j := 3528) x y (op := (.add 12212 12226))
    (extract (j:=66) moments_read (by decide) (by rfl)) (by decide)

theorem r12231 : reg x y 12231 = reg x y 12215 + reg x y 12229 :=
  dynamic (j := 3529) x y (op := (.add 12215 12229))
    (extract (j:=67) moments_read (by decide) (by rfl)) (by decide)

theorem r12232 : reg x y 12232 = reg x y 12168 * reg x y 10894 :=
  dynamic (j := 3530) x y (op := (.mul 12168 10894))
    (extract (j:=68) moments_read (by decide) (by rfl)) (by decide)

theorem r12233 : reg x y 12233 = reg x y 12169 * reg x y 10895 :=
  dynamic (j := 3531) x y (op := (.mul 12169 10895))
    (extract (j:=69) moments_read (by decide) (by rfl)) (by decide)

theorem r12234 : reg x y 12234 = -reg x y 12233 :=
  dynamic (j := 3532) x y (op := (.neg 12233))
    (extract (j:=70) moments_read (by decide) (by rfl)) (by decide)

theorem r12235 : reg x y 12235 = reg x y 12232 + reg x y 12234 :=
  dynamic (j := 3533) x y (op := (.add 12232 12234))
    (extract (j:=71) moments_read (by decide) (by rfl)) (by decide)

theorem r12236 : reg x y 12236 = reg x y 12169 * reg x y 10894 :=
  dynamic (j := 3534) x y (op := (.mul 12169 10894))
    (extract (j:=72) moments_read (by decide) (by rfl)) (by decide)

theorem r12237 : reg x y 12237 = reg x y 12168 * reg x y 10895 :=
  dynamic (j := 3535) x y (op := (.mul 12168 10895))
    (extract (j:=73) moments_read (by decide) (by rfl)) (by decide)

theorem r12238 : reg x y 12238 = reg x y 12236 + reg x y 12237 :=
  dynamic (j := 3536) x y (op := (.add 12236 12237))
    (extract (j:=74) moments_read (by decide) (by rfl)) (by decide)

theorem r12239 : reg x y 12239 = reg x y 12235 * reg x y 10091 :=
  dynamic (j := 3537) x y (op := (.mul 12235 10091))
    (extract (j:=75) moments_read (by decide) (by rfl)) (by decide)

theorem r12240 : reg x y 12240 = reg x y 12238 * reg x y 10092 :=
  dynamic (j := 3538) x y (op := (.mul 12238 10092))
    (extract (j:=76) moments_read (by decide) (by rfl)) (by decide)

theorem r12241 : reg x y 12241 = -reg x y 12240 :=
  dynamic (j := 3539) x y (op := (.neg 12240))
    (extract (j:=77) moments_read (by decide) (by rfl)) (by decide)

theorem r12242 : reg x y 12242 = reg x y 12239 + reg x y 12241 :=
  dynamic (j := 3540) x y (op := (.add 12239 12241))
    (extract (j:=78) moments_read (by decide) (by rfl)) (by decide)

theorem r12243 : reg x y 12243 = reg x y 12238 * reg x y 10091 :=
  dynamic (j := 3541) x y (op := (.mul 12238 10091))
    (extract (j:=79) moments_read (by decide) (by rfl)) (by decide)

theorem r12244 : reg x y 12244 = reg x y 12235 * reg x y 10092 :=
  dynamic (j := 3542) x y (op := (.mul 12235 10092))
    (extract (j:=80) moments_read (by decide) (by rfl)) (by decide)

theorem r12245 : reg x y 12245 = reg x y 12243 + reg x y 12244 :=
  dynamic (j := 3543) x y (op := (.add 12243 12244))
    (extract (j:=81) moments_read (by decide) (by rfl)) (by decide)

theorem r12246 : reg x y 12246 = -reg x y 12242 :=
  dynamic (j := 3544) x y (op := (.neg 12242))
    (extract (j:=82) moments_read (by decide) (by rfl)) (by decide)

theorem r12247 : reg x y 12247 = -reg x y 12245 :=
  dynamic (j := 3545) x y (op := (.neg 12245))
    (extract (j:=83) moments_read (by decide) (by rfl)) (by decide)

theorem r12248 : reg x y 12248 = reg x y 12230 + reg x y 12246 :=
  dynamic (j := 3546) x y (op := (.add 12230 12246))
    (extract (j:=84) moments_read (by decide) (by rfl)) (by decide)

theorem r12249 : reg x y 12249 = reg x y 12231 + reg x y 12247 :=
  dynamic (j := 3547) x y (op := (.add 12231 12247))
    (extract (j:=85) moments_read (by decide) (by rfl)) (by decide)

theorem r12250 : reg x y 12250 = reg x y 4 * reg x y 12249 :=
  dynamic (j := 3548) x y (op := (.mul 4 12249))
    (extract (j:=86) moments_read (by decide) (by rfl)) (by decide)

theorem r12251 : reg x y 12251 = -reg x y 12250 :=
  dynamic (j := 3549) x y (op := (.neg 12250))
    (extract (j:=87) moments_read (by decide) (by rfl)) (by decide)

theorem r12252 : reg x y 12252 = reg x y 4 * reg x y 12248 :=
  dynamic (j := 3550) x y (op := (.mul 4 12248))
    (extract (j:=88) moments_read (by decide) (by rfl)) (by decide)

theorem r12253 : reg x y 12253 = -8 :=
  by
  have h := dynamic (j := 3551) x y (op := (.const (-8000000000000000000000000000000000000000000000000000000000000)))
    (extract (j:=89) moments_read (by decide) (by rfl)) (by decide)
  norm_num [value,Gauss.den] at h
  exact h

theorem r12254 : reg x y 12254 = reg x y 12251 * reg x y 12253 :=
  dynamic (j := 3552) x y (op := (.mul 12251 12253))
    (extract (j:=90) moments_read (by decide) (by rfl)) (by decide)

theorem r12255 : reg x y 12255 = -reg x y 28 :=
  dynamic (j := 3553) x y (op := (.neg 28))
    (extract (j:=91) moments_read (by decide) (by rfl)) (by decide)

theorem r12256 : reg x y 12256 = reg x y 11525 * reg x y 12255 :=
  dynamic (j := 3554) x y (op := (.mul 11525 12255))
    (extract (j:=92) moments_read (by decide) (by rfl)) (by decide)

theorem r12257 : reg x y 12257 = reg x y 11526 * reg x y 12255 :=
  dynamic (j := 3555) x y (op := (.mul 11526 12255))
    (extract (j:=93) moments_read (by decide) (by rfl)) (by decide)

theorem r12258 : reg x y 12258 = reg x y 12256 * reg x y 25 :=
  dynamic (j := 3556) x y (op := (.mul 12256 25))
    (extract (j:=94) moments_read (by decide) (by rfl)) (by decide)

theorem r12259 : reg x y 12259 = reg x y 12257 * reg x y 25 :=
  dynamic (j := 3557) x y (op := (.mul 12257 25))
    (extract (j:=95) moments_read (by decide) (by rfl)) (by decide)

theorem r12260 : reg x y 12260 = reg x y 12165 * reg x y 10091 :=
  dynamic (j := 3558) x y (op := (.mul 12165 10091))
    (extract (j:=96) moments_read (by decide) (by rfl)) (by decide)

theorem r12261 : reg x y 12261 = reg x y 12166 * reg x y 10092 :=
  dynamic (j := 3559) x y (op := (.mul 12166 10092))
    (extract (j:=97) moments_read (by decide) (by rfl)) (by decide)

theorem r12262 : reg x y 12262 = -reg x y 12261 :=
  dynamic (j := 3560) x y (op := (.neg 12261))
    (extract (j:=98) moments_read (by decide) (by rfl)) (by decide)

theorem r12263 : reg x y 12263 = reg x y 12260 + reg x y 12262 :=
  dynamic (j := 3561) x y (op := (.add 12260 12262))
    (extract (j:=99) moments_read (by decide) (by rfl)) (by decide)

theorem r12264 : reg x y 12264 = reg x y 12166 * reg x y 10091 :=
  dynamic (j := 3562) x y (op := (.mul 12166 10091))
    (extract (j:=100) moments_read (by decide) (by rfl)) (by decide)

theorem r12265 : reg x y 12265 = reg x y 12165 * reg x y 10092 :=
  dynamic (j := 3563) x y (op := (.mul 12165 10092))
    (extract (j:=101) moments_read (by decide) (by rfl)) (by decide)

theorem r12266 : reg x y 12266 = reg x y 12264 + reg x y 12265 :=
  dynamic (j := 3564) x y (op := (.add 12264 12265))
    (extract (j:=102) moments_read (by decide) (by rfl)) (by decide)

theorem r12267 : reg x y 12267 = reg x y 12067 * reg x y 25 :=
  dynamic (j := 3565) x y (op := (.mul 12067 25))
    (extract (j:=103) moments_read (by decide) (by rfl)) (by decide)

theorem r12268 : reg x y 12268 = reg x y 12068 * reg x y 25 :=
  dynamic (j := 3566) x y (op := (.mul 12068 25))
    (extract (j:=104) moments_read (by decide) (by rfl)) (by decide)

theorem r12269 : reg x y 12269 = -reg x y 12267 :=
  dynamic (j := 3567) x y (op := (.neg 12267))
    (extract (j:=105) moments_read (by decide) (by rfl)) (by decide)

theorem r12270 : reg x y 12270 = -reg x y 12268 :=
  dynamic (j := 3568) x y (op := (.neg 12268))
    (extract (j:=106) moments_read (by decide) (by rfl)) (by decide)

theorem r12271 : reg x y 12271 = reg x y 12258 + reg x y 12269 :=
  dynamic (j := 3569) x y (op := (.add 12258 12269))
    (extract (j:=107) moments_read (by decide) (by rfl)) (by decide)

theorem r12272 : reg x y 12272 = reg x y 12259 + reg x y 12270 :=
  dynamic (j := 3570) x y (op := (.add 12259 12270))
    (extract (j:=108) moments_read (by decide) (by rfl)) (by decide)

theorem r12273 : reg x y 12273 = reg x y 12263 * reg x y 12271 :=
  dynamic (j := 3571) x y (op := (.mul 12263 12271))
    (extract (j:=109) moments_read (by decide) (by rfl)) (by decide)

theorem r12274 : reg x y 12274 = reg x y 12266 * reg x y 12272 :=
  dynamic (j := 3572) x y (op := (.mul 12266 12272))
    (extract (j:=110) moments_read (by decide) (by rfl)) (by decide)

theorem r12275 : reg x y 12275 = -reg x y 12274 :=
  dynamic (j := 3573) x y (op := (.neg 12274))
    (extract (j:=111) moments_read (by decide) (by rfl)) (by decide)

theorem r12276 : reg x y 12276 = reg x y 12273 + reg x y 12275 :=
  dynamic (j := 3574) x y (op := (.add 12273 12275))
    (extract (j:=112) moments_read (by decide) (by rfl)) (by decide)

theorem r12277 : reg x y 12277 = reg x y 12266 * reg x y 12271 :=
  dynamic (j := 3575) x y (op := (.mul 12266 12271))
    (extract (j:=113) moments_read (by decide) (by rfl)) (by decide)

theorem r12278 : reg x y 12278 = reg x y 12263 * reg x y 12272 :=
  dynamic (j := 3576) x y (op := (.mul 12263 12272))
    (extract (j:=114) moments_read (by decide) (by rfl)) (by decide)

theorem r12279 : reg x y 12279 = reg x y 12277 + reg x y 12278 :=
  dynamic (j := 3577) x y (op := (.add 12277 12278))
    (extract (j:=115) moments_read (by decide) (by rfl)) (by decide)

theorem r12280 : reg x y 12280 = reg x y 12168 * reg x y 10253 :=
  dynamic (j := 3578) x y (op := (.mul 12168 10253))
    (extract (j:=116) moments_read (by decide) (by rfl)) (by decide)

theorem r12281 : reg x y 12281 = reg x y 12169 * reg x y 10254 :=
  dynamic (j := 3579) x y (op := (.mul 12169 10254))
    (extract (j:=117) moments_read (by decide) (by rfl)) (by decide)

theorem r12282 : reg x y 12282 = -reg x y 12281 :=
  dynamic (j := 3580) x y (op := (.neg 12281))
    (extract (j:=118) moments_read (by decide) (by rfl)) (by decide)

theorem r12283 : reg x y 12283 = reg x y 12280 + reg x y 12282 :=
  dynamic (j := 3581) x y (op := (.add 12280 12282))
    (extract (j:=119) moments_read (by decide) (by rfl)) (by decide)

theorem r12284 : reg x y 12284 = reg x y 12169 * reg x y 10253 :=
  dynamic (j := 3582) x y (op := (.mul 12169 10253))
    (extract (j:=120) moments_read (by decide) (by rfl)) (by decide)

theorem r12285 : reg x y 12285 = reg x y 12168 * reg x y 10254 :=
  dynamic (j := 3583) x y (op := (.mul 12168 10254))
    (extract (j:=121) moments_read (by decide) (by rfl)) (by decide)

theorem r12286 : reg x y 12286 = reg x y 12284 + reg x y 12285 :=
  dynamic (j := 3584) x y (op := (.add 12284 12285))
    (extract (j:=122) moments_read (by decide) (by rfl)) (by decide)

theorem r12287 : reg x y 12287 = reg x y 12258 + reg x y 12267 :=
  dynamic (j := 3585) x y (op := (.add 12258 12267))
    (extract (j:=123) moments_read (by decide) (by rfl)) (by decide)

theorem r12288 : reg x y 12288 = reg x y 12259 + reg x y 12268 :=
  dynamic (j := 3586) x y (op := (.add 12259 12268))
    (extract (j:=124) moments_read (by decide) (by rfl)) (by decide)

theorem r12289 : reg x y 12289 = reg x y 12283 * reg x y 12287 :=
  dynamic (j := 3587) x y (op := (.mul 12283 12287))
    (extract (j:=125) moments_read (by decide) (by rfl)) (by decide)

theorem r12290 : reg x y 12290 = reg x y 12286 * reg x y 12288 :=
  dynamic (j := 3588) x y (op := (.mul 12286 12288))
    (extract (j:=126) moments_read (by decide) (by rfl)) (by decide)

theorem r12291 : reg x y 12291 = -reg x y 12290 :=
  dynamic (j := 3589) x y (op := (.neg 12290))
    (extract (j:=127) moments_read (by decide) (by rfl)) (by decide)

theorem r12292 : reg x y 12292 = reg x y 12289 + reg x y 12291 :=
  dynamic (j := 3590) x y (op := (.add 12289 12291))
    (extract (j:=128) moments_read (by decide) (by rfl)) (by decide)

theorem r12293 : reg x y 12293 = reg x y 12286 * reg x y 12287 :=
  dynamic (j := 3591) x y (op := (.mul 12286 12287))
    (extract (j:=129) moments_read (by decide) (by rfl)) (by decide)

theorem r12294 : reg x y 12294 = reg x y 12283 * reg x y 12288 :=
  dynamic (j := 3592) x y (op := (.mul 12283 12288))
    (extract (j:=130) moments_read (by decide) (by rfl)) (by decide)

theorem r12295 : reg x y 12295 = reg x y 12293 + reg x y 12294 :=
  dynamic (j := 3593) x y (op := (.add 12293 12294))
    (extract (j:=131) moments_read (by decide) (by rfl)) (by decide)

theorem r12296 : reg x y 12296 = reg x y 12276 + reg x y 12292 :=
  dynamic (j := 3594) x y (op := (.add 12276 12292))
    (extract (j:=132) moments_read (by decide) (by rfl)) (by decide)

theorem r12297 : reg x y 12297 = reg x y 12279 + reg x y 12295 :=
  dynamic (j := 3595) x y (op := (.add 12279 12295))
    (extract (j:=133) moments_read (by decide) (by rfl)) (by decide)

theorem r12298 : reg x y 12298 = reg x y 12171 * reg x y 10894 :=
  dynamic (j := 3596) x y (op := (.mul 12171 10894))
    (extract (j:=134) moments_read (by decide) (by rfl)) (by decide)

theorem r12299 : reg x y 12299 = reg x y 12172 * reg x y 10895 :=
  dynamic (j := 3597) x y (op := (.mul 12172 10895))
    (extract (j:=135) moments_read (by decide) (by rfl)) (by decide)

theorem r12300 : reg x y 12300 = -reg x y 12299 :=
  dynamic (j := 3598) x y (op := (.neg 12299))
    (extract (j:=136) moments_read (by decide) (by rfl)) (by decide)

theorem r12301 : reg x y 12301 = reg x y 12298 + reg x y 12300 :=
  dynamic (j := 3599) x y (op := (.add 12298 12300))
    (extract (j:=137) moments_read (by decide) (by rfl)) (by decide)

theorem r12302 : reg x y 12302 = reg x y 12172 * reg x y 10894 :=
  dynamic (j := 3600) x y (op := (.mul 12172 10894))
    (extract (j:=138) moments_read (by decide) (by rfl)) (by decide)

theorem r12303 : reg x y 12303 = reg x y 12171 * reg x y 10895 :=
  dynamic (j := 3601) x y (op := (.mul 12171 10895))
    (extract (j:=139) moments_read (by decide) (by rfl)) (by decide)

theorem r12304 : reg x y 12304 = reg x y 12302 + reg x y 12303 :=
  dynamic (j := 3602) x y (op := (.add 12302 12303))
    (extract (j:=140) moments_read (by decide) (by rfl)) (by decide)

theorem r12305 : reg x y 12305 = reg x y 12301 * reg x y 12067 :=
  dynamic (j := 3603) x y (op := (.mul 12301 12067))
    (extract (j:=141) moments_read (by decide) (by rfl)) (by decide)

theorem r12306 : reg x y 12306 = reg x y 12304 * reg x y 12068 :=
  dynamic (j := 3604) x y (op := (.mul 12304 12068))
    (extract (j:=142) moments_read (by decide) (by rfl)) (by decide)

theorem r12307 : reg x y 12307 = -reg x y 12306 :=
  dynamic (j := 3605) x y (op := (.neg 12306))
    (extract (j:=143) moments_read (by decide) (by rfl)) (by decide)

theorem r12308 : reg x y 12308 = reg x y 12305 + reg x y 12307 :=
  dynamic (j := 3606) x y (op := (.add 12305 12307))
    (extract (j:=144) moments_read (by decide) (by rfl)) (by decide)

theorem r12309 : reg x y 12309 = reg x y 12304 * reg x y 12067 :=
  dynamic (j := 3607) x y (op := (.mul 12304 12067))
    (extract (j:=145) moments_read (by decide) (by rfl)) (by decide)

theorem r12310 : reg x y 12310 = reg x y 12301 * reg x y 12068 :=
  dynamic (j := 3608) x y (op := (.mul 12301 12068))
    (extract (j:=146) moments_read (by decide) (by rfl)) (by decide)

theorem r12311 : reg x y 12311 = reg x y 12309 + reg x y 12310 :=
  dynamic (j := 3609) x y (op := (.add 12309 12310))
    (extract (j:=147) moments_read (by decide) (by rfl)) (by decide)

theorem r12312 : reg x y 12312 = reg x y 12296 + reg x y 12308 :=
  dynamic (j := 3610) x y (op := (.add 12296 12308))
    (extract (j:=148) moments_read (by decide) (by rfl)) (by decide)

theorem r12313 : reg x y 12313 = reg x y 12297 + reg x y 12311 :=
  dynamic (j := 3611) x y (op := (.add 12297 12311))
    (extract (j:=149) moments_read (by decide) (by rfl)) (by decide)

theorem r12314 : reg x y 12314 = reg x y 12312 * reg x y 12253 :=
  dynamic (j := 3612) x y (op := (.mul 12312 12253))
    (extract (j:=150) moments_read (by decide) (by rfl)) (by decide)

theorem r13374 : reg x y 13374 = reg x y 11525 * reg x y 11525 :=
  dynamic (j := 4672) x y (op := (.mul 11525 11525))
    (extract (j:=9) resultOps_read (by decide) (by rfl)) (by decide)

theorem r13375 : reg x y 13375 = reg x y 11526 * reg x y 11526 :=
  dynamic (j := 4673) x y (op := (.mul 11526 11526))
    (extract (j:=10) resultOps_read (by decide) (by rfl)) (by decide)

theorem r13376 : reg x y 13376 = reg x y 13374 + reg x y 13375 :=
  dynamic (j := 4674) x y (op := (.add 13374 13375))
    (extract (j:=11) resultOps_read (by decide) (by rfl)) (by decide)

theorem r13377 : reg x y 13377 = reg x y 12067 * reg x y 12067 :=
  dynamic (j := 4675) x y (op := (.mul 12067 12067))
    (extract (j:=12) resultOps_read (by decide) (by rfl)) (by decide)

theorem r13378 : reg x y 13378 = reg x y 12068 * reg x y 12068 :=
  dynamic (j := 4676) x y (op := (.mul 12068 12068))
    (extract (j:=13) resultOps_read (by decide) (by rfl)) (by decide)

theorem r13379 : reg x y 13379 = reg x y 13377 + reg x y 13378 :=
  dynamic (j := 4677) x y (op := (.add 13377 13378))
    (extract (j:=14) resultOps_read (by decide) (by rfl)) (by decide)

theorem r13380 : reg x y 13380 = reg x y 13376 + reg x y 13379 :=
  dynamic (j := 4678) x y (op := (.add 13376 13379))
    (extract (j:=15) resultOps_read (by decide) (by rfl)) (by decide)

theorem r13381 : reg x y 13381 = reg x y 13380 * reg x y 37 :=
  dynamic (j := 4679) x y (op := (.mul 13380 37))
    (extract (j:=16) resultOps_read (by decide) (by rfl)) (by decide)

theorem r13382 : reg x y 13382 = reg x y 12184 * reg x y 26 :=
  dynamic (j := 4680) x y (op := (.mul 12184 26))
    (extract (j:=17) resultOps_read (by decide) (by rfl)) (by decide)

theorem r13383 : reg x y 13383 = reg x y 13382 * reg x y 8733 :=
  dynamic (j := 4681) x y (op := (.mul 13382 8733))
    (extract (j:=18) resultOps_read (by decide) (by rfl)) (by decide)

theorem r13384 : reg x y 13384 = reg x y 12184 * reg x y 2 :=
  dynamic (j := 4682) x y (op := (.mul 12184 2))
    (extract (j:=19) resultOps_read (by decide) (by rfl)) (by decide)

theorem r13385 : reg x y 13385 = reg x y 13384 * reg x y 12201 :=
  dynamic (j := 4683) x y (op := (.mul 13384 12201))
    (extract (j:=20) resultOps_read (by decide) (by rfl)) (by decide)

theorem r13386 : reg x y 13386 = reg x y 13385 * reg x y 27 :=
  dynamic (j := 4684) x y (op := (.mul 13385 27))
    (extract (j:=21) resultOps_read (by decide) (by rfl)) (by decide)

theorem r13387 : reg x y 13387 = reg x y 12184 * reg x y 12189 :=
  dynamic (j := 4685) x y (op := (.mul 12184 12189))
    (extract (j:=22) resultOps_read (by decide) (by rfl)) (by decide)

theorem r13388 : reg x y 13388 = reg x y 13387 * reg x y 8733 :=
  dynamic (j := 4686) x y (op := (.mul 13387 8733))
    (extract (j:=23) resultOps_read (by decide) (by rfl)) (by decide)

theorem r13389 : reg x y 13389 = reg x y 13388 * reg x y 27 :=
  dynamic (j := 4687) x y (op := (.mul 13388 27))
    (extract (j:=24) resultOps_read (by decide) (by rfl)) (by decide)

theorem r13391 : reg x y 13391 = reg x y 8715 * reg x y 12201 :=
  dynamic (j := 4689) x y (op := (.mul 8715 12201))
    (extract (j:=26) resultOps_read (by decide) (by rfl)) (by decide)

theorem r13394 : reg x y 13394 = reg x y 8715 * reg x y 13381 :=
  dynamic (j := 4692) x y (op := (.mul 8715 13381))
    (extract (j:=29) resultOps_read (by decide) (by rfl)) (by decide)

theorem r13395 : reg x y 13395 = reg x y 8715 * reg x y 13383 :=
  dynamic (j := 4693) x y (op := (.mul 8715 13383))
    (extract (j:=30) resultOps_read (by decide) (by rfl)) (by decide)

theorem r13396 : reg x y 13396 = reg x y 8715 * reg x y 12254 :=
  dynamic (j := 4694) x y (op := (.mul 8715 12254))
    (extract (j:=31) resultOps_read (by decide) (by rfl)) (by decide)

theorem r13397 : reg x y 13397 = reg x y 8715 * reg x y 13386 :=
  dynamic (j := 4695) x y (op := (.mul 8715 13386))
    (extract (j:=32) resultOps_read (by decide) (by rfl)) (by decide)

theorem r13398 : reg x y 13398 = reg x y 8715 * reg x y 13389 :=
  dynamic (j := 4696) x y (op := (.mul 8715 13389))
    (extract (j:=33) resultOps_read (by decide) (by rfl)) (by decide)

theorem r13399 : reg x y 13399 = reg x y 8715 * reg x y 12314 :=
  dynamic (j := 4697) x y (op := (.mul 8715 12314))
    (extract (j:=34) resultOps_read (by decide) (by rfl)) (by decide)
end
end Bolza.Cub.Trace
