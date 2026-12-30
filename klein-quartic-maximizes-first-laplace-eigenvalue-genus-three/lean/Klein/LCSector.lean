import LCTrack

/-! # The boundary words and their mod-two chains -/
namespace Klein.Primitive
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 24000

namespace Lifted
variable {l : ℕ → ℝ}

namespace Darts

structure Pattern (a : Cycles l) (i j k : ℕ) where
  code : Code
  angle : Fin 3 → ℝ
  pos : ∀ i, 0 ≤ angle i
  chain : Arc → Coordinates
  first : chain (0,false) + chain (0,true) = a.v i
  second : chain (1,false) + chain (1,true) = a.v j
  third : chain (2,false) + chain (2,true) = a.v k

namespace Pattern
variable {a : Cycles l} {i j k : ℕ} (p : Pattern a i j k)
def mean := (p.angle 0 + p.angle 1 + p.angle 2)/3
def turn (short : Bool) (w : List Arc) :=
  (w.map (fun x => if short then π-p.angle x.1 else p.angle x.1)).sum
def hom (w : List Arc) := (w.map p.chain).sum

def T (d x : Bool) := A p.code d x
def S (d : Bool) := H p.code d

theorem nonneg : 0 ≤ p.mean := div_nonneg (add_nonneg (add_nonneg (p.pos _) (p.pos _))
  (p.pos _)) (by norm_num)
theorem triTurn (d x : Bool) : p.turn true (p.T d x) = 3*(π-p.mean) := by
  unfold turn T mean
  simp only [if_true]
  rw [each p.code d x (fun i => π-p.angle i)]
  ring
theorem hexTurn (d : Bool) : p.turn false (p.S d) = 6*p.mean := by
  unfold turn S mean
  rw [around]
  simp
  ring

theorem classes (d : Bool) : p.hom (p.T d true) =
    (fun t => a.v i t + a.v j t + a.v k t) - p.hom (p.T d false) := by
  apply eq_sub_of_add_eq'
  unfold hom T
  rw [split,p.first,p.second,p.third]
  rfl
theorem full (d : Bool) : p.hom (p.S d) =
    (fun t => a.v i t + a.v j t + a.v k t) := by
  unfold hom S
  rw [around,p.first,p.second,p.third]
  rfl

#print axioms full
end Pattern
end Darts

end Lifted
end
end Klein.Primitive
