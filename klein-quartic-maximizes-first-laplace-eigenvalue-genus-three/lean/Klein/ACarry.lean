import ARound

/-! # The six closed arcs cover all three periodic carriers
The forward piece may be the whole geodesic. The proof also applies
when one of the intervals is a single point. -/
namespace Klein.Primitive.Lifted.Darts
open Pf Pf.Homology Short Real Finset
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4400000
set_option maxRecDepth 35000
variable {l : ℕ → ℝ} {a : Cycles l} {i j k : ℕ}


theorem arc_cover {Y : Type} {L : ℝ} (f : ℝ → Y) (h : Function.Periodic f L)
    (p : 0 < L) (u : Interval L) (b : Bool) (t : ℝ) :
    ∃ e : Bool, ∃ r ∈ Set.Icc 0 (u.width e), f (advance u.r r (e ^^ b)) = f t := by
  let s := toIcoMod p u.r t
  have z : u.r ≤ s ∧ s < u.r + L := toIcoMod_mem_Ico p _ _
  have a : f s = f t := h.sub_zsmul_eq _
  have g : u.width b + u.width (!b) = L := by
    cases b <;> simpa [add_comm] using u.total
  by_cases k : s-u.r ≤ u.width b
  · exact ⟨b,s-u.r,⟨sub_nonneg.mpr z.1,k⟩,by simpa [advance] using a⟩
  · refine ⟨!b,u.r+L-s,⟨by linarith [z.2],by linarith⟩,?_⟩
    have e : advance u.r (u.r+L-s) ((!b) ^^ b) = s-L := by
      cases b <;> simp [advance] <;> ring
    rw [e,h.sub_eq,a]

variable (m : Marks a i j k) (C : Catalog a) (S : C.Surface)

def containsArcs := ∀ x : Arc, ∀ r ∈ Set.Icc 0 (m.width x), m.pathAt x r ∈ C.inside S

theorem whole (h : containsArcs m C S) (q : Fin 3) :
    C.carries S (Marks.carrier (i:=i) (j:=j) (k:=k) q) := by
  intro u
  let n := Marks.carrier (i:=i) (j:=j) (k:=k) q
  obtain ⟨b,t,p,e⟩ := arc_cover (a.path n) (a.primitive n) (a.positiveLength n)
    (m.interval q) (m.swap q) u
  have f := h (q,b) t (by rw [m.widthAt];exact p)
  rw [← e]
  exact f

theorem all_carriers (h : containsArcs m C S) : ∀ r ∈ [i,j,k], C.carries S r := by
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with e|e|e
  · subst r;exact whole m C S h 0
  · subst r;exact whole m C S h 1
  · subst r;exact whole m C S h 2

#print axioms all_carriers
end
end Klein.Primitive.Lifted.Darts
