import NineteenCodeQuadratic

/-! # The two signed cubic contractions in the triangle code -/
namespace Bolza.Cub.Trace
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 18000
attribute [local irreducible] reg
variable (x y : ℝ)

def firstSplit :=
  let a := mu x y
  let g := grad x y
  (-8 : ℝ) * (a 2*g 0*g 1 + a 0*g 1*g 2 - a 1*g 2*g 0).im

def mixed :=
  let a := mu x y
  let g := grad x y
  let l := corr x y
  let v := -((Real.sqrt 3/2:ℝ):ℂ)*l 0
  (-8 : ℝ) * (a 0*g 0*(v-((1/2:ℝ):ℂ)*l 1) + a 1*g 1*(v+((1/2:ℝ):ℂ)*l 1) + a 2*g 2*l 1).re

theorem firstSplit_eq : reg x y 12254 = firstSplit x y := by
  rw [r12254,r12253,r12251,r12250,r12249,r12247,r12245,r12244,
    r12243,r12238,r12237,r12236,r12235,r12234,r12233,r12232,
    r12231,r12229,r12228,r12227,r12222,r12221,r12220,r12219,
    r12218,r12217,r12216,r12215,r12214,r12213,r12208,r12207,
    r12206,r12205,r12204,r12203,r12202,r4,r1]
  simp [firstSplit,mu,grad,pair,Complex.mul_re,Complex.mul_im]
  ring

theorem mixed_eq : reg x y 12314 = mixed x y := by
  rw [r12314,r12312,r12308,r12307,r12306,r12305,r12304,r12303,
    r12302,r12301,r12300,r12299,r12298,r12296,r12292,r12291,
    r12290,r12289,r12288,r12287,r12286,r12285,r12284,r12283,
    r12282,r12281,r12280,r12276,r12275,r12274,r12273,r12272,
    r12271,r12270,r12269,r12268,r12267,r12266,r12265,r12264,
    r12263,r12262,r12261,r12260,r12259,r12258,r12257,r12256,
    r12255,r12253,r28,r26,r25]
  simp [mixed,mu,grad,corr,pair,Complex.mul_re,Complex.mul_im]
  ring

#print axioms firstSplit_eq
#print axioms mixed_eq
end
end Bolza.Cub.Trace
