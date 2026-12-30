import BoxCover

/-! The gradients for the individual seam entries are linear combinations of
the three coordinate vectors. This connects the face-independent formula for
the marked lengths to the affine inequalities. -/
namespace Klein.Box
open Real Finset Seam
noncomputable section
set_option maxHeartbeats 3200000

def Cell.guarded (b : Cell) := ∀ i : Fin 12, i.val < 6 → 1.96465 ≤ b.lo i

structure Segment (b : Cell) (x : Point) : Prop where
  guard : b.guarded
  inside : b.inside x

variable {b : Cell} {x : Point}

theorem Segment.floor (s : Segment b x) (i : Fin 12) (hi : i.val < 6) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, 1.96465 ≤ b.center i + b.delta x i*t := by
  intro t ht
  have r := s.guard i hi
  have l := (s.inside i).1
  have u := (s.inside i).2
  have c : 0 ≤ b.center i-1.96465 := by unfold Cell.center; linarith
  have d : 0 ≤ x i-1.96465 := by linarith
  unfold Cell.delta
  linarith only [mul_nonneg c (sub_nonneg.mpr ht.2),mul_nonneg d ht.1]

theorem dot_add (a d y : Point) : dot (a+d) y = dot a y + dot d y := by
  simp only [dot,Pi.add_apply,add_mul,sum_add_distrib]

def basis (i : Fin 12) (a : ℝ) : Point := fun j => if j=i then a else 0

theorem dot_basis (i : Fin 12) (a : ℝ) (y : Point) : dot (basis i a) y = a*y i := by
  simp [dot,basis]

/-- The two crossed cuffs and the third cuff in the pair of pants.
The sign is the product of the two signs in the state expansion. -/
structure Link where
  i : Fin 12
  j : Fin 12
  k : Fin 12
  hi : i.val < 6
  hj : j.val < 6
  hk : k.val < 6
  sign : ℝ
  sq : sign^2 = 1

namespace Link
variable (a : Link)

def plusArg (z : Point) := (z a.i + a.sign*z a.j + z a.k)/2
def minusArg (z : Point) := (z a.i + a.sign*z a.j - z a.k)/2
def value (z : Point) : ℝ :=
  ((log (cosh (a.plusArg z))+log (cosh (a.minusArg z)))+
    (-log (sinh (z a.i)) + -log (sinh (z a.j)))) / 2

def grad (z : Point) : Point :=
  let p := sinh (a.plusArg z) / cosh (a.plusArg z)
  let q := sinh (a.minusArg z) / cosh (a.minusArg z)
  basis a.i ((p+q)/4-cosh (z a.i)/sinh (z a.i)/2) +
  basis a.j (a.sign*(p+q)/4-cosh (z a.j)/sinh (z a.j)/2) +
  basis a.k ((p-q)/4)

def remainder (r : Point) := (r a.i+r a.j+r a.k)^2/8 + 0.0211*(r a.i^2+r a.j^2)

def piece (s : Segment b x) : Piece where
  p := a.plusArg b.center
  q := a.minusArg b.center
  r := b.center a.i
  t := b.center a.j
  u := b.delta x a.i
  v := a.sign * b.delta x a.j
  w := b.delta x a.k
  d := b.delta x a.j
  i := b.radius a.i
  j := b.radius a.j
  k := b.radius a.k
  hu := b.bound s.inside _
  hv := by
    have e : |a.sign| = 1 := by
      have u : |a.sign| ^ 2 = 1 := by simpa using a.sq
      nlinarith [abs_nonneg a.sign]
    rw [abs_mul,e,one_mul]
    exact b.bound s.inside _
  hw := b.bound s.inside _
  hd := by rw [mul_pow,a.sq,one_mul]
  hr := s.floor a.i a.hi
  ht := s.floor a.j a.hj

theorem start (s : Segment b x) : (a.piece s).jet.f 0 = a.value b.center := by
  simp only [piece,Piece.jet,half,plus,cl,sl,value,mul_zero,add_zero]

theorem finish (s : Segment b x) : (a.piece s).jet.f 1 = a.value x := by
  have p : a.plusArg b.center + a.plusArg (b.delta x) = a.plusArg x := by
    unfold plusArg Cell.delta; ring
  have q : a.minusArg b.center + a.minusArg (b.delta x) = a.minusArg x := by
    unfold minusArg Cell.delta; ring
  have c (i : Fin 12) : b.center i + b.delta x i = x i := by unfold Cell.delta; ring
  unfold plusArg at p
  unfold minusArg at q
  simp only [piece,Piece.jet,half,plus,cl,sl,value,plusArg,minusArg,mul_one,p,q,c]

theorem derivative (s : Segment b x) : (a.piece s).jet.g 0 = dot (a.grad b.center) (b.delta x) := by
  simp only [piece,Piece.jet,half,plus,cl,sl,grad,dot_add,dot_basis,mul_zero,add_zero]
  ring
end Link

/-- A route is one sign state of a circuit. The displacement and the factor
1/2 enter as an affine functional and an additive constant, respectively. -/
structure Route where
  c : ℝ
  v : Point
  links : List Link

namespace Route
variable (p : Route)
def value (z : Point) := p.c + dot p.v z + (p.links.map (fun a => a.value z)).sum
def grad (z : Point) := p.v + (p.links.map (fun a => a.grad z)).sum
def remainder (r : Point) := (p.links.map (fun a => a.remainder r)).sum

def exponent (s : Segment b x) : Exponent :=
  ⟨p.c + dot p.v b.center,dot p.v (b.delta x),p.links.map (fun a => a.piece s)⟩

theorem start (s : Segment b x) : (p.exponent s).jet.f 0 = p.value b.center := by
  have h (L : List Link) : (combine (L.map (fun a => a.piece s))).f 0 =
      (L.map (fun a => a.value b.center)).sum := by
    induction L with
    | nil => simp [combine,aff]
    | cons a L ih => simp only [List.map_cons,combine,plus,Link.start,ih,List.sum_cons]
  simp only [exponent,Exponent.jet,plus,aff,h,value,mul_zero,add_zero]

theorem finish (s : Segment b x) : (p.exponent s).jet.f 1 = p.value x := by
  have h (L : List Link) : (combine (L.map (fun a => a.piece s))).f 1 =
      (L.map (fun a => a.value x)).sum := by
    induction L with
    | nil => simp [combine,aff]
    | cons a L ih => simp only [List.map_cons,combine,plus,Link.finish,ih,List.sum_cons]
  have e : dot p.v (b.delta x) = dot p.v x - dot p.v b.center := by
    simp only [dot,Cell.delta,mul_sub,sum_sub_distrib]
  simp only [exponent,Exponent.jet,plus,aff,h,value,mul_one,e]
  ring

theorem derivative (s : Segment b x) : (p.exponent s).jet.g 0 = dot (p.grad b.center) (b.delta x) := by
  have h (L : List Link) : (combine (L.map (fun a => a.piece s))).g 0 =
      dot (L.map (fun a => a.grad b.center)).sum (b.delta x) := by
    induction L with
    | nil => simp [combine,aff,dot]
    | cons a L ih => simp only [List.map_cons,combine,plus,Link.derivative,ih,List.sum_cons,dot_add]
  simp only [exponent,Exponent.jet,plus,aff,h,grad,dot_add]

theorem error (s : Segment b x) : (p.exponent s).error = p.remainder b.radius := by
  simp [exponent,Exponent.error,remainder,List.map_map,Function.comp_def,Piece.error,Link.piece,Link.remainder]
end Route

#print axioms Route.derivative
#print axioms Route.finish
end
end Klein.Box
