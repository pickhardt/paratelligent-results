import JGCharts
/-! # Explicit integral symplectic model of the doubled pants graph

In the basis dual to the three chords of the star at 0, the cuff
vectors are the three fundamental cycle flows. Reflection fixes the
head and acts by J x - y on the tail, with J the all-ones matrix. -/
namespace Klein.Pants.Weave
open Mark Pf Pf.Homology Primitive
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 40000
namespace Integral
variable {g c q : Mark.L}

def edgeV (c : Mark.L) (p : ℕ) : Coordinates :=
  fun k => if k.val<3 then 0 else flow c (k.val-3) p

def headV (c : Mark.L) (i : ℕ) (k : Fin 6) : ℤ := flow c i (name c (3+k.val))

def total (c : Mark.L) (i : ℕ) := headV c i 0 + headV c i 1 + headV c i 2

def wt (c : Mark.L) (i : ℕ) (k : Fin 6) (p : ℕ) := flow c i p * edgeV c p k

def evalSum (r : Lift) (w : Lift) (s : Mark.L) := (s.map (fun p => r p * w p)).sum

def base (i : ℕ) : Lift := fun _ => if i<4 then 1 else 0

def Conditions (c : Mark.L) :=
  (∀ i : Fin 7, ∀ p ∈ c, headV c i 0 * edgeV c p 3 + headV c i 1 * edgeV c p 4 +
      headV c i 2 * edgeV c p 5 = flow c i p) ∧
  (∀ i : Fin 7, ∀ k : Fin 6, 3 ≤ k.val →
      (total c i - evalSum (base i) (wt c i k) c) % 2 = 0) ∧ c.Nodup

instance (c : Mark.L) : Decidable (Conditions c) := by unfold Conditions;infer_instance

theorem good (n : Primitive.Named g c q) : Conditions c := by
  rcases n with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

def loopV (c : Mark.L) (i : ℕ) (r : Lift) : Coordinates := fun k =>
  if k.val<3 then headV c i k else (total c i - evalSum r (wt c i k) c) / 2

def reflV : Coordinates →+ Coordinates where
  toFun x := fun k => if k.val < 3 then x k else x 0 + x 1 + x 2 - x k
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp; split <;> ring

theorem congruence {r s : Lift} (w : Lift) (e : ∀ p ∈ c, r p = s p) : evalSum r w c = evalSum s w c := by
  unfold evalSum
  apply congrArg List.sum
  exact List.map_congr_left fun p hp => by rw [e _ hp]

theorem update {r : Lift} (w : Lift) (nd : c.Nodup) {p : ℕ} (hp : p ∈ c) (k : ℤ) :
    evalSum (Function.update r p (r p + 2*k)) w c =
    evalSum r w c + 2*k*w p := by
  induction c with
  | nil => simp at hp
  | cons j s ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    simp only [evalSum,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hp with rfl|h
    · change _ + evalSum _ w s = _
      rw [Function.update_self,congruence (s:=r) w
        (fun i hi => Function.update_of_ne (fun (t : i = p) => a (t ▸ hi)) _ _)]
      unfold evalSum
      ring
    · change _ + evalSum _ w s = _
      rw [Function.update_of_ne (show j ≠ p from fun e => a (e.symm ▸ h)),ih b h]
      unfold evalSum
      ring

theorem neg (r w : Lift) (s : Mark.L) : evalSum (-r) w s = -evalSum r w s := by
  induction s with
  | nil => simp [evalSum]
  | cons p s h => simp only [evalSum,List.map_cons,List.sum_cons,Pi.neg_apply] at *;rw [h]; ring

theorem even {i : ℕ} {r : Lift} (v : Legal c i r) (w : Lift) :
    (evalSum r w c - evalSum (base i) w c) % 2 = 0 := by
  induction c with
  | nil => simp [evalSum]
  | cons p c ih =>
    have h := v p List.mem_cons_self
    specialize ih (fun t ht => v t (List.mem_cons_of_mem _ ht))
    suffices e : (r p*w p - base i p*w p)%2=0 by
      unfold evalSum at *
      simp only [List.map_cons,List.sum_cons]
      omega
    by_cases hi : i<4
    · rw [if_pos hi] at h
      obtain ⟨t,rw'⟩ := h
      rw [rw',base,if_pos hi,show (2*t+1)*w p-1*w p=2*(t*w p) from by ring]
      omega
    · rw [if_neg hi] at h
      obtain ⟨t,rw'⟩ := h
      rw [rw',base,if_neg hi,show (t+t)*w p-0*w p=2*(t*w p) from by ring]
      omega

def witness (n : Primitive.Named g c q) : Double c where
  cuff := edgeV c
  loop := loopV c
  disjoint := by
    intro i _ j _
    change intersection _ _ = 0
    norm_num [intersection,edgeV]
  read := by
    intro i hi r _ p hp
    change intersection _ _ = _
    have t := (good n).1 ⟨i,hi⟩ p hp
    norm_num [intersection,edgeV,loopV] at *
    exact t
  same := by
    intro i _ r s e
    ext k
    simp only [loopV,congruence (r:=r) (s:=s) _ e]
  deck := by
    intro i _ r _ p hp k
    funext j
    rw [Pi.sub_apply,Pi.smul_apply,zsmul_eq_mul,Int.cast_id,loopV,loopV]
    by_cases h : j.val<3
    · simp [h,edgeV]
    rw [if_neg h,if_neg h,update _ (good n).2.2 hp]
    have e : 2*k*wt c i j p = 2*((k * flow c i p)*edgeV c p j) := by unfold wt;ring
    rw [e]
    omega
  mirror := reflV
  anti := by
    intro x y
    change intersection _ _ = -intersection _ _
    norm_num [reflV,intersection,show ¬ (3 : Fin 6).val < 3 by decide,
      show ¬ (4 : Fin 6).val < 3 by decide,show ¬ (5 : Fin 6).val < 3 by decide]
    ring
  reverse := by
    intro i hi r ok
    funext k
    by_cases h : k.val<3
    · simp [reflV,h,loopV]
    have m := (good n).2.1 ⟨i,hi⟩ k (by omega)
    have t := even ok (wt c i k)
    norm_num [reflV,loopV,h,neg]
    have eq (A B C : ℤ) (u : (A-C)%2 = 0) (v : (B-C)%2 = 0) :
        A - (A-B)/2 = (A+B)/2 := by
      have p := Int.emod_add_ediv (A-C) 2
      rw [u] at p
      omega
    exact eq _ _ _ m t
#print axioms witness
end Integral
end
end Klein.Pants.Weave

namespace Klein.Pants
open Primitive Weave
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5400000
set_option maxRecDepth 40000
variable {X E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : X} {model : E → X} {l : ℕ → ℝ} {lam : ℝ} {torus : ℕ → ℕ → ℕ → Prop}

/-- It suffices to transport the actual cut data to the fixed integral
model on the star basis. No choice of a reference double is required. -/
def StarCuts (atlas : Atlas M K model) (x : X) (surface : Primitive.Surface l) : Prop :=
  ∀ g c q (n : Primitive.Named g c q) rank, Match surface g c q rank →
    ∀ z : ℤ, Mark.Sign z → ∃ p : M, atlas.forget p = x ∧
      Nonempty (Weave.Cut (Integral.witness n) surface g q rank (atlas.C.coord p) z)

theorem StarCuts.cutModel {atlas : Atlas M K model} {x : X} {s : Primitive.Surface l}
    (h : StarCuts atlas x s) : CutModel atlas x s :=
  fun g c q n => ⟨Integral.witness n,h g c q n⟩

theorem StarCuts.charts {atlas : Atlas M K model} {x : X}
    {u : Primitive.Geometry lam l torus} (h : StarCuts atlas x u.surface) :
    u.Charts (atlas.Words x l) := h.cutModel.charts

#print axioms StarCuts.charts
end
end Klein.Pants
