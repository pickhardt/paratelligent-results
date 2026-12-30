import TwentyNormal
import NineteenTilesDisk

/-! # The orbit of every point consists of at most 96 points -/
namespace Bolza.Quasi.Mirrors
open MeasureTheory Set
noncomputable section
namespace Frame
variable {X : Type} [MeasurableSpace X] {μ : Measure X} (f : Frame μ)

def closed (y : X) := range (fun k => f.act (Flag.word k) y)

theorem finite (y : X) : (f.closed y).Finite := finite_range _
theorem self_mem (y : X) : y ∈ f.closed y := ⟨0,rfl⟩

theorem act_run (w : Word) (y : X) :
    f.act w y = Flag.run (fun i => f.g i) w y := by
  induction w <;> simp_all [act,Flag.run]

theorem act_append (u v : Word) (y : X) :
    f.act (u ++ v) y = f.act u (f.act v y) := by
  simp only [act_run,Flag.run_append]

variable {f} (a : Relations (f.g 0) (f.g 1) (f.g 2))
include a

theorem reduce (w : Word) (y : X) :
    f.act w y = f.act (Flag.word (Flag.normal w)) y := by
  rw [act_run,act_run]
  exact Flag.reduce (g:=fun i => f.g i) a w y

theorem step (i : Letter) (k : Fin 96) (y : X) :
    f.g i (f.act (Flag.word k) y) = f.act (Flag.word (Flag.next i k)) y := by
  rw [act_run,act_run]
  exact Flag.act_step (g:=fun i => f.g i) a i k y

theorem stable {z y : X} (h : z ∈ f.closed y) (i : Letter) : f.g i z ∈ f.closed y := by
  obtain ⟨k,rfl⟩ := h
  exact ⟨Flag.next i k,(step a i k y).symm⟩

private theorem undo (i : Letter) (x : X) : ∃ w : Word, f.act w (f.g i x) = x := by
  fin_cases i
  · exact ⟨[0],a.ff x⟩
  · exact ⟨[1,1,1,1,1,1,1],a.rr x⟩
  · exact ⟨[2],a.cc x⟩

private theorem undo_all (w : Word) (x : X) : ∃ v : Word, f.act v (f.act w x) = x := by
  induction w with
  | nil => exact ⟨[],rfl⟩
  | cons i w ih =>
    obtain ⟨u,hu⟩ := undo a i (f.act w x)
    obtain ⟨v,hv⟩ := ih
    exact ⟨v ++ u,by rw [act_append,act,hu,hv]⟩

theorem reverse {y z : X} (h : z ∈ f.closed y) : y ∈ f.closed z := by
  obtain ⟨k,rfl⟩ := h
  obtain ⟨v,hv⟩ := undo_all a (Flag.word k) y
  exact ⟨Flag.normal v,(reduce a _ _).symm.trans hv⟩

#print axioms reduce
#print axioms reverse
end Frame
end
end Bolza.Quasi.Mirrors
