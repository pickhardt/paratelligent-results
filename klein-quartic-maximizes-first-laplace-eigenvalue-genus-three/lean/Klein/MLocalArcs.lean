import MCommon

/-! Each arc is tested on its own. The reference times are the genuine
crossings in one directed period of the original lifted geodesic.
No ordering of lifts between distinct pants or curves is supplied. -/
namespace Klein.Pants.Weave.Paving
open Box Box.Tetra Real Mark Pf Pf.Homology Primitive Primitive.Lifted Strip
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5200000
set_option maxRecDepth 38000
variable {l : ℕ → ℝ} {C : Cycles l} {D : Weave.Deck C.surface}
  {a : Anchored D} {g c q : Mark.L} {rank : ℕ → ℕ} {B : Connector D c rank}

namespace Joint
variable {n : Primitive.Named g c q} {m : Match C.surface g c q rank}
  {t : ℕ} {x : Point}

def next (w : Mark.L) (p : ℕ) := (back w p).tail.headD (w.headD 0)

def prev (w : Mark.L) (k : ℕ) := w.getD ((w.idxOf k + w.length - 1) % w.length) 0

def Rotates (c : Mark.L) : Prop :=
  ∀ j : Fin 7, let w := slots c j
               ∀ p ∈ w, next w p ∈ w ∧ prev w (next w p) = p ∧ prev w p ∈ w

instance (c : Mark.L) : Decidable (Rotates c) := by unfold Rotates; infer_instance

theorem rotates (n : Primitive.Named g c q) : Rotates c := by
  rcases n with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> decide +kernel

/-- Unwrap a single directed lap starting at the first labelled crossing. -/
def unwrap (e L start z : ℝ) := if e * (z - start) < 0 then z + e * L else z

theorem one_lap {L start z : ℝ} (u : start ∈ Set.Ico 0 L) (v : z ∈ Set.Ico 0 L)
    {e : ℤ} (s : Mark.Sign e) : e * (unwrap e L start z - start) ∈ Set.Ico 0 L := by
  obtain ⟨a,b⟩ := u
  obtain ⟨d,f⟩ := v
  rcases s with rfl|rfl <;> norm_num [unwrap,Set.mem_Ico] <;> split <;> constructor <;> linarith

def whenAt (C : Cycles l) (rank : ℕ → ℕ) (c : Mark.L) (t : ℕ) (e : ℤ) (p : ℕ) :=
  let z := fun k => (C.cross (rank t) (rank k)).1
  unwrap e (l (rank t)) (z ((itineraryOf c t).headD 0)) (z p)

theorem crossing (n : Primitive.Named g c q) (m : Match C.surface g c q rank)
    (ht : t ∈ g) (tc : t ∉ c) {p : ℕ} (hp : p ∈ itineraryOf c t) (e : ℤ) :
    C.path (rank t) (whenAt C rank c t e p) =
      C.path (rank p) (C.cross (rank t) (rank p)).2 := by
  have h := (C.center (Transit.hit n m ht tc hp)).2.2.2
  unfold whenAt unwrap
  dsimp only
  split
  · rw [←zsmul_eq_mul,(C.primitive (rank t)).zsmul e]
    exact h
  · exact h

def returnMap (D : Weave.Deck C.surface) (i : ℕ) (e : ℤ) (w : Mark.L) (p : ℕ) (f : D.Γ) :=
  if (back w p).tail = [] then D.axis i ^ e * f else f

/-- At a terminal cuff k, independently place the two bounding
lines of this pant in the covering plane. Both must pass through
the corresponding lifted crossing points. The starting line is
transported backwards across that one segment. -/
def LocalArc (a : Anchored D) (B : Connector D c rank) (t : ℕ) (e : ℤ) (k : ℕ) : Prop :=
  let w := itineraryOf c t
  let j := circuitOf c t
  let p := prev w k
  let time := whenAt C rank c t e
  ∃ f : D.Γ, ∃ s u : ℝ,
    onLift a (rank t) (time k) (f * B.arm j k) (rank k) s ∧
    onLift a (rank t) (time p)
      (returnMap D (rank t) e w p f * (B.segment j p)⁻¹ * B.arm j p) (rank p) u

theorem gate_next (n : Primitive.Named g c q) (a : Anchored D) (i : ℕ) (e : ℤ)
    (F : ℕ → D.Γ) (j : Fin 7) :
    let w := slots c j
    Steps w (fun p r => returnMap D i e w p (F (next w p)) = gate a i e F w r) := by
  intro w b p r h
  have eq : back w p = p :: r := suffix w ((Strip.check n).1 j).1 b p r h
  rw [next,returnMap,eq,List.tail_cons]
  cases r <;> simp [gate]

def localTransit (n : Primitive.Named g c q) {e : ℤ} (sg : Mark.Sign e)
    (each : ∀ k ∈ itineraryOf c t, LocalArc a B t e k) : Transit a B t := by
  let w := itineraryOf c t
  let j := circuitOf c t
  unfold LocalArc at each
  dsimp only at each
  choose! F s u H using each
  refine ⟨e,sg,F,whenAt C rank c t e,s,fun p => u (next w p),fun k hk => (H k hk).1,?_⟩
  intro b p r h
  have hp : p ∈ w := by change w = _ at h; rw [h]; simp
  obtain ⟨hk,hp',_⟩ := rotates n j p hp
  have E := (H _ hk).2
  change prev w (next w p) = p at hp'
  change onLift a _ (whenAt C rank c t e (prev w (next w p)))
    (returnMap D (rank t) e w (prev w (next w p)) (F (next w p)) *
      (B.segment j (prev w (next w p)))⁻¹ * B.arm j (prev w (next w p)))
    (rank (prev w (next w p))) (u (next w p)) at E
  rw [hp'] at E
  have G : returnMap D (rank t) e w p (F (next w p)) = gate a (rank t) e F w r :=
    gate_next n a (rank t) e F j b p r h
  rw [G] at E
  exact E

#print axioms localTransit
end Joint
end
end Klein.Pants.Weave.Paving
