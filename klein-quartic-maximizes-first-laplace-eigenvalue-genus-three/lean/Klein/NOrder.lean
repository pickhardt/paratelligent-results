import VPrincipal
import CMTiles
import Mathlib.Tactic.FinCases

/-! # The glued model and the group of the quartic: the arithmetic
Eight hexagons are placed in the hyperbolic plane by the 24 elements of the
principal group of the quartic that translate along their cuffs. In the
quaternion order over `ℤ[η]`, `η = 2 cos (2π/7)`, it is checked by computation
that the cuffs of each pair of pants have product one, that the two hexagons at each
of the 12 seams differ by an element of the group, and that at each of the six
gluings an element of the group carries one cuff to the inverse of the other with
the twist `s`. -/
namespace Klein.Order
open Stability.Tiles.Triangulation
open Hurwitz (eta t)
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 34000

/-! ### Exact arithmetic -/

/-- `x + y η + z η²`, with `η³ + η² - 2 η - 1 = 0`. -/
@[ext] structure Int3 where
  x : ℤ
  y : ℤ
  z : ℤ
deriving DecidableEq

namespace Int3
def add (a b : Int3) : Int3 := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def neg (a : Int3) : Int3 := ⟨-a.x,-a.y,-a.z⟩
/-- The product, reduced by `η³ = 1+2η-η²` and `η⁴ = -1-η+3η²`. -/
def mul (a b : Int3) : Int3 :=
  let p := a.y*b.z+a.z*b.y
  let q := a.z*b.z
  ⟨a.x*b.x+p-q,a.x*b.y+a.y*b.x+2*p-q,a.x*b.z+a.y*b.y+a.z*b.x-p+3*q⟩
instance : Add Int3 := ⟨add⟩
instance : Neg Int3 := ⟨neg⟩
instance : Mul Int3 := ⟨mul⟩
def real (a : Int3) : ℝ := a.x+a.y*eta+a.z*eta^2

theorem root : eta^3 = 1+2*eta-eta^2 := by
  have h := Hurwitz.eta_spec.1; unfold cubic at h; linear_combination h
theorem real_add (a b : Int3) : (a+b).real = a.real+b.real := by
  change (add a b).real = _; simp only [real,add]; push_cast; ring
theorem real_neg (a : Int3) : (-a).real = -a.real := by
  change (neg a).real = _; simp only [real,neg]; push_cast; ring
theorem real_mul (a b : Int3) : (a*b).real = a.real*b.real := by
  change (mul a b).real = _
  simp only [real,mul]; push_cast
  linear_combination -((a.y*b.z+a.z*b.y)+(a.z*b.z)*(eta-1))*root
theorem real_mem (a : Int3) : a.real ∈ KSV.integers := ⟨a.x,a.y,a.z,rfl⟩
end Int3

/-- Quaternions in the basis `1, g₂, g₃, g₂g₃` of the order. -/
@[ext] structure Quat where
  a : Int3
  b : Int3
  c : Int3
  d : Int3
deriving DecidableEq

namespace Quat
def T : Int3 := ⟨-1,1,1⟩
def add (p q : Quat) : Quat := ⟨p.a+q.a,p.b+q.b,p.c+q.c,p.d+q.d⟩
def scale (r : Int3) (p : Quat) : Quat := ⟨r*p.a,r*p.b,r*p.c,r*p.d⟩
def mul (p q : Quat) : Quat :=
  ⟨p.a*q.a+ -(p.b*q.b)+ -(p.c*q.c)+ -(T*(p.c*q.b))+ -(p.d*q.b)+ -(p.d*q.d),
   p.a*q.b+p.b*q.a+p.c*q.b+p.c*q.d+ -(T*(p.d*q.b))+ -(p.d*q.c),
   p.a*q.c+p.c*q.a+ -(p.b*q.d)+p.c*q.c+ -(T*(p.c*q.d))+p.d*q.b,
   p.a*q.d+p.d*q.a+p.b*q.c+ -(p.c*q.b)+p.d*q.c+ -(T*(p.d*q.d))⟩
instance : Add Quat := ⟨add⟩
instance : Mul Quat := ⟨mul⟩
def one : Quat := ⟨⟨1,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩
def nrd (p : Quat) : Int3 := p.a*p.a+p.b*p.b+p.c*p.c+p.d*p.d+p.a*p.c+ -(T*(p.a*p.d))+T*(p.b*p.c)+p.b*p.d
def trace (p : Quat) : Int3 := p.a+p.a+p.c+ -(T*p.d)

def real (p : Quat) : RealQuaternion := (p.a.real,p.b.real,p.c.real,p.d.real)
def mat (p : Quat) : SplitMatrix := realSplit p.real

theorem real_T : T.real = t eta := by simp only [T,Int3.real,t]; push_cast; ring

theorem mat_mul (p q : Quat) : (p*q).mat = p.mat*q.mat := by
  rw [mat,mat,mat,←realSplit_mul]
  apply congrArg realSplit
  change (mul p q).real = _
  simp only [real,mul,RealQuaternion.product,Int3.real_add,Int3.real_neg,Int3.real_mul,real_T]
  ext <;> simp only <;> ring
theorem mat_add (p q : Quat) : (p+q).mat = p.mat+q.mat := by
  rw [mat,mat,mat,←map_add]
  apply congrArg realSplit
  change (add p q).real = _
  simp only [real,add,Int3.real_add]; rfl
theorem mat_scale (r : Int3) (p : Quat) : (scale r p).mat = r.real • p.mat := by
  rw [mat,mat,←map_smul]
  apply congrArg realSplit
  simp only [real,scale,Int3.real_mul]; rfl
theorem mat_one : one.mat = 1 := by
  rw [mat,←realSplit_one]; apply congrArg realSplit
  simp [real,one,Int3.real]
theorem mat_det (p : Quat) : p.mat.det = p.nrd.real := by
  rw [mat,realSplit_det]
  simp only [real,RealQuaternion.nrd,nrd,Int3.real_add,Int3.real_neg,Int3.real_mul,real_T]; ring

/-- The element `1 + (2-η) r` of the principal congruence group. -/
def lift (r : Quat) : Quat := one+scale ⟨2,-1,0⟩ r

theorem lift_mem {r : Quat} (h : (lift r).nrd = ⟨1,0,0⟩) : (lift r).mat ∈ KSV.principalGroup := by
  rw [KSV.same]
  refine ⟨?_,r.mat,⟨_,r.a.real_mem,_,r.b.real_mem,_,r.c.real_mem,_,r.d.real_mem,rfl⟩,?_⟩
  · rw [mat_det,h]; simp [Int3.real]
  · rw [lift,mat_add,mat_one,mat_scale]
    congr 2; simp only [Int3.real]; push_cast; ring
end Quat
open Quat

/-! ### The tables -/

def cuffTable : Fin 24 → Quat := ![
  ⟨⟨-3,-7,-3⟩,⟨-3,-7,-3⟩,⟨3,9,4⟩,⟨0,0,0⟩⟩,
  ⟨⟨-3,-7,-3⟩,⟨4,13,6⟩,⟨-3,-7,-3⟩,⟨-3,-9,-4⟩⟩,
  ⟨⟨-29,-79,-35⟩,⟨13,38,17⟩,⟨7,20,9⟩,⟨-26,-74,-33⟩⟩,
  ⟨⟨-3,-7,-3⟩,⟨-3,-7,-3⟩,⟨3,9,4⟩,⟨0,0,0⟩⟩,
  ⟨⟨-211,-589,-262⟩,⟨75,211,94⟩,⟨78,218,97⟩,⟨-189,-530,-236⟩⟩,
  ⟨⟨-29,-79,-35⟩,⟨13,38,17⟩,⟨7,20,9⟩,⟨-26,-74,-33⟩⟩,
  ⟨⟨0,2,1⟩,⟨3,7,3⟩,⟨-3,-9,-4⟩,⟨0,0,0⟩⟩,
  ⟨⟨-133,-371,-165⟩,⟨41,113,50⟩,⟨55,153,68⟩,⟨-116,-324,-144⟩⟩,
  ⟨⟨-22,-59,-26⟩,⟨3,7,3⟩,⟨12,32,14⟩,⟨-16,-45,-20⟩⟩,
  ⟨⟨0,2,1⟩,⟨3,7,3⟩,⟨-3,-9,-4⟩,⟨0,0,0⟩⟩,
  ⟨⟨-6,-14,-6⟩,⟨-3,-9,-4⟩,⟨6,16,7⟩,⟨-1,-4,-2⟩⟩,
  ⟨⟨-22,-59,-26⟩,⟨3,7,3⟩,⟨12,32,14⟩,⟨-16,-45,-20⟩⟩,
  ⟨⟨0,2,1⟩,⟨-4,-13,-6⟩,⟨3,7,3⟩,⟨3,9,4⟩⟩,
  ⟨⟨-3,-7,-3⟩,⟨12,32,14⟩,⟨-7,-20,-9⟩,⟨-6,-16,-7⟩⟩,
  ⟨⟨-10,-27,-12⟩,⟨12,32,14⟩,⟨-3,-9,-4⟩,⟨-12,-32,-14⟩⟩,
  ⟨⟨0,2,1⟩,⟨-4,-13,-6⟩,⟨3,7,3⟩,⟨3,9,4⟩⟩,
  ⟨⟨-52,-144,-64⟩,⟨39,108,48⟩,⟨3,7,3⟩,⟨-55,-153,-68⟩⟩,
  ⟨⟨-10,-27,-12⟩,⟨12,32,14⟩,⟨-3,-9,-4⟩,⟨-12,-32,-14⟩⟩,
  ⟨⟨26,74,33⟩,⟨-13,-38,-17⟩,⟨-7,-20,-9⟩,⟨26,74,33⟩⟩,
  ⟨⟨-191,-533,-237⟩,⟨113,315,140⟩,⟨35,97,43⟩,⟨-191,-535,-238⟩⟩,
  ⟨⟨-68,-189,-84⟩,⟨35,97,43⟩,⟨16,45,20⟩,⟨-65,-182,-81⟩⟩,
  ⟨⟨26,74,33⟩,⟨-13,-38,-17⟩,⟨-7,-20,-9⟩,⟨26,74,33⟩⟩,
  ⟨⟨-98,-274,-122⟩,⟨42,117,52⟩,⟨30,85,38⟩,⟨-91,-254,-113⟩⟩,
  ⟨⟨-68,-189,-84⟩,⟨35,97,43⟩,⟨16,45,20⟩,⟨-65,-182,-81⟩⟩]

def seamTable : Fin 12 → Quat := ![
  ⟨⟨0,2,1⟩,⟨3,7,3⟩,⟨-3,-9,-4⟩,⟨0,0,0⟩⟩,
  ⟨⟨-29,-79,-35⟩,⟨13,38,17⟩,⟨7,20,9⟩,⟨-26,-74,-33⟩⟩,
  ⟨⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨-3,-7,-3⟩,⟨-3,-7,-3⟩,⟨3,9,4⟩,⟨0,0,0⟩⟩,
  ⟨⟨-22,-59,-26⟩,⟨3,7,3⟩,⟨12,32,14⟩,⟨-16,-45,-20⟩⟩,
  ⟨⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨-3,-7,-3⟩,⟨4,13,6⟩,⟨-3,-7,-3⟩,⟨-3,-9,-4⟩⟩,
  ⟨⟨-10,-27,-12⟩,⟨12,32,14⟩,⟨-3,-9,-4⟩,⟨-12,-32,-14⟩⟩,
  ⟨⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨-29,-79,-35⟩,⟨13,38,17⟩,⟨7,20,9⟩,⟨-26,-74,-33⟩⟩,
  ⟨⟨-68,-189,-84⟩,⟨35,97,43⟩,⟨16,45,20⟩,⟨-65,-182,-81⟩⟩,
  ⟨⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩]

def edgeTable : Fin 6 → Quat := ![
  ⟨⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,
  ⟨⟨6,18,8⟩,⟨-7,-20,-9⟩,⟨3,7,3⟩,⟨7,20,9⟩⟩,
  ⟨⟨54,151,67⟩,⟨-23,-65,-29⟩,⟨-16,-45,-20⟩,⟨49,139,62⟩⟩,
  ⟨⟨-14,-40,-18⟩,⟨16,45,20⟩,⟨-3,-7,-3⟩,⟨-19,-52,-23⟩⟩]


/-- The translation along the cuff `j` of the hexagon `(v,b)`. -/
def cuff (v : Fin 4) (b : Bool) (j : Fin 3) : Quat :=
  lift (cuffTable ⟨6*v.val+(if b then 0 else 3)+j.val,by have := v.isLt; have := j.isLt; split_ifs <;> omega⟩)
/-- The group element across the seam between the cuffs `j` and `j+1`. -/
def seam (v : Fin 4) (j : Fin 3) : Quat := lift (seamTable ⟨3*v.val+j.val,by have := v.isLt; have := j.isLt; omega⟩)
/-- The group element across the gluing `i`. -/
def edge (i : Fin 6) : Quat := lift (edgeTable i)

theorem cuff_norm : ∀ v b j, (cuff v b j).nrd = ⟨1,0,0⟩ := by decide +kernel
theorem seam_norm : ∀ v j, (seam v j).nrd = ⟨1,0,0⟩ := by decide +kernel
theorem edge_norm : ∀ i, (edge i).nrd = ⟨1,0,0⟩ := by decide +kernel

/-- Every cuff translates by the systole: its trace is `-(2+3η+η²) = -2 cosh 4s`. -/
theorem cuff_trace : ∀ v b j, (cuff v b j).trace = ⟨-2,-3,-1⟩ := by decide +kernel

/-- The three cuffs of a hexagon have product one. -/
theorem pants : ∀ v, cuff v true 2*cuff v true 1*cuff v true 0 = one ∧
    cuff v false 0*cuff v false 1*cuff v false 2 = one := by decide +kernel

/-- Across a seam the two adjacent cuffs of one hexagon go to those of the other. -/
theorem seams : ∀ v j, seam v j*cuff v true j = cuff v false j*seam v j ∧
    seam v j*cuff v true (j+1) = cuff v false (j+1)*seam v j := by decide +kernel

/-- Across a gluing a cuff goes to the inverse of the cuff on the other side. -/
theorem edges : ∀ i, cuff (Hexagonal.origin i).1 true (Hexagonal.origin i).2*edge i*
    cuff (Hexagonal.target i).1 true (Hexagonal.target i).2 = edge i := by decide +kernel

/-! ### The twist -/

/-- Twice the traceless part, a normal vector of the axis. -/
def axis (p : Quat) : Quat := scale ⟨2,0,0⟩ p+scale (-p.trace) one

/-- A multiple of the foot, on the cuff `j`, of the common perpendicular with the
cuff `j+2`: the vector `(2 cosh 4s - 2) n' + 2 cosh 4s · n`. -/
def foot (v : Fin 4) (j : Fin 3) : Quat :=
  scale ⟨0,3,1⟩ (axis (cuff v true (j+2)))+scale ⟨2,3,1⟩ (axis (cuff v true j))

/-- Across a gluing the foot moves by the length `s` along the cuff: with
`k = 4 cosh s cosh 2s = sinh 4s / sinh s`, the image `f` of the foot of the target
satisfies `4 k f = 4 k cosh s · f₀ - [n,f₀]`. -/
theorem twists : ∀ i, scale ⟨0,12,8⟩ (edge i*foot (Hexagonal.target i).1 (Hexagonal.target i).2) =
    (scale ⟨4,14,6⟩ (foot (Hexagonal.origin i).1 (Hexagonal.origin i).2)+
      scale ⟨-1,0,0⟩ (axis (cuff (Hexagonal.origin i).1 true (Hexagonal.origin i).2)*foot (Hexagonal.origin i).1 (Hexagonal.origin i).2)+
      foot (Hexagonal.origin i).1 (Hexagonal.origin i).2*axis (cuff (Hexagonal.origin i).1 true (Hexagonal.origin i).2))*edge i := by
  decide +kernel

/-! ### In the group of the quartic -/

theorem cuff_mem (v : Fin 4) (b : Bool) (j : Fin 3) : (cuff v b j).mat ∈ KSV.principalGroup := lift_mem (cuff_norm v b j)
theorem seam_mem (v : Fin 4) (j : Fin 3) : (seam v j).mat ∈ KSV.principalGroup := lift_mem (seam_norm v j)
theorem edge_mem (i : Fin 6) : (edge i).mat ∈ KSV.principalGroup := lift_mem (edge_norm i)

#print axioms twists
#print axioms edges
#print axioms cuff_mem
end
end Klein.Order
