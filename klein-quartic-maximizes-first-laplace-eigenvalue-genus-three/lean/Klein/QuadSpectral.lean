import QuadCompose
import QuadRows
import Cluster
/-! A line directly under each spectral test on the required window.
The proof avoids a derivative bound for this part of the argument. -/
namespace Klein.Quad
open Real
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

noncomputable def spectral (p : Poly) (D : ℤ) (x : ℝ) : ℝ :=
  ev p (25/16*(x-1/4)) / D / exp (25/16*(x-1/4)/2)

def lineCheck (p : Poly) (D : ℤ) (z line : Poly) : Poly :=
  plus (sc (R 24 * 100000000) (compose (sc 2 z) p))
       (sc (-(S^p.length)*D) (mul line (upperP z 24)))

private theorem rearrange {r s d v u a b : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hd : 0 < d) (hv : 0 < v)
    (ha : 0 ≤ a) (hu : r*v ≤ u)
    (h : 0 ≤ r*100000000*(s*b) + -s*d*(a*u)) :
    a/100000000 ≤ b/d/v := by
  rw [le_div_iff₀ hv, le_div_iff₀ hd]
  apply le_of_mul_le_mul_left _ (mul_pos hr hs)
  linarith only [h,mul_le_mul_of_nonneg_left hu (mul_nonneg hs.le (mul_nonneg hd.le ha))]

theorem lineBound {p z line : Poly} {D : ℤ} (hd : 0 < D)
    (ok : Signs.check 0 (argument (lineCheck p D z line)) = true)
    {x t : ℝ} (ht : 0 < t) (hu : t ≤ 4)
    (hz : ev z t / S = 25/16*(x-1/4)/2) (hx : 0 ≤ x) (hx' : x ≤ 3)
    (hl : 0 ≤ ev line t) :
    ev line t / 100000000 ≤ spectral p D x := by
  have a := interval ok ht hu
  rw [lineCheck,evalPlus,evalSc,evalCompose,evalSc,evalSc,evalMul] at a
  push_cast at a
  rw [show 2 * ev z t / (S:ℝ) = 25/16*(x-1/4) by rw [mul_div_assoc, hz]; ring] at a
  have h := majorant z 24 t ⟨12,rfl⟩ (by
    rw [hz]; norm_num; rw [div_le_iff₀ (by norm_num),abs_le]; constructor <;> linarith)
  rw [hz] at h
  exact rearrange (rPos 24) (pow_pos sPos _) (by exact_mod_cast hd)
    (exp_pos _) hl h a

def originZ : Poly := [-195312500000000]
def bandZ : Poly := [1896822575468750,3125000000000]
def lowerLine (g c : ℤ) : Poly := [g+c,-400000*c]

theorem zeroBound {p : Poly} {D z : ℤ} (hd : 0 < D) (hz : 0 ≤ z)
    (ok : Signs.check 0 (argument (lineCheck p D originZ [z])) = true) :
    (z:ℝ)/100000000 ≤ spectral p D 0 := by
  simpa [ev] using lineBound hd ok (x:=0) (t:=1) (by norm_num) (by norm_num)
    (by norm_num [originZ,S,ev]) le_rfl (by norm_num)
    (by simp [ev]; exact hz)

theorem windowBound {p : Poly} {D g c : ℤ} (hd : 0 < D)
    (c0 : 0 ≤ c) (hc : c ≤ 200) (hg : 9000000000 ≤ g)
    (ok : Signs.check 0 (argument (lineCheck p D bandZ (lowerLine g c))) = true)
    (x : ℝ) (hx : G ≤ x) (hu : x ≤ G+0.0142) :
    g/100000000 - (c:ℝ)*(x-G) ≤ spectral p D x := by
  let t := 250*(x-G+0.00000001)
  have tl : 0 < t := by unfold t; linarith
  have tu : t ≤ 4 := by unfold t; linarith
  have e : ev (lowerLine g c) t / 100000000 = g/100000000 - (c:ℝ)*(x-G) := by
    simp [t,lowerLine,ev]; ring
  rw [← e]
  apply lineBound hd ok tl tu
  · norm_num [bandZ,S,t,G,ev]; ring
  · unfold G at hx; linarith
  · unfold G at hu; linarith
  · have cc : (c:ℝ) ≤ 200 := by exact_mod_cast hc
    have gg : (9000000000:ℝ) ≤ g := by exact_mod_cast hg
    have nn : 0 ≤ (c:ℝ) := by exact_mod_cast c0
    linarith only [e,gg,cc,mul_le_mul_of_nonneg_left hu nn]

theorem zero409 : 1828.32849 ≤ spectral p409 D409 0 := by
  apply le_trans _ (zeroBound (p:=p409) (D:=D409) (z:=182832849000)
    (by decide) (by decide) (by native_decide))
  norm_num

theorem lower409 (x : ℝ) (hx : G ≤ x) (hu : x ≤ G+0.0142) :
    153.88144 - 169*(x-G) ≤ spectral p409 D409 x := by
  apply le_trans _ (windowBound (p:=p409) (D:=D409) (g:=15388144000) (c:=169)
    (by decide) (by decide) (by decide) (by decide) (by native_decide) x hx hu)
  norm_num

theorem zero412 : 1557.11427 ≤ spectral p412 D412 0 := by
  apply le_trans _ (zeroBound (p:=p412) (D:=D412) (z:=155711427000)
    (by decide) (by decide) (by native_decide))
  norm_num

theorem lower412 (x : ℝ) (hx : G ≤ x) (hu : x ≤ G+0.0142) :
    129.44599 - 143*(x-G) ≤ spectral p412 D412 x := by
  apply le_trans _ (windowBound (p:=p412) (D:=D412) (g:=12944599000) (c:=143)
    (by decide) (by decide) (by decide) (by decide) (by native_decide) x hx hu)
  norm_num

theorem zero419 : 1164.41639 ≤ spectral p419 D419 0 := by
  apply le_trans _ (zeroBound (p:=p419) (D:=D419) (z:=116441639000)
    (by decide) (by decide) (by native_decide))
  norm_num

theorem lower419 (x : ℝ) (hx : G ≤ x) (hu : x ≤ G+0.0142) :
    94.00586 - 105*(x-G) ≤ spectral p419 D419 x := by
  apply le_trans _ (windowBound (p:=p419) (D:=D419) (g:=9400586000) (c:=105)
    (by decide) (by decide) (by decide) (by decide) (by native_decide) x hx hu)
  norm_num
end Klein.Quad
