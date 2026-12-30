import RDirection

/-! # Scalar tests from regular vector modes

A scalar test is a function whose multiples by arbitrary constant vectors
are sums of constants and global modes. Projecting a vector mode gives
such a test by rank-one postcomposition. Conversely, projecting just one
of these lifts recovers the scalar function and its derivatives. -/
namespace Klein.Stability.Tiles.Triangulation
open MeasureTheory ComplexTest
open scoped ComplexConjugate Topology
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 28000
variable {S B : Type} [TopologicalSpace S] [MeasurableSpace S]
  [MeasurableSpace B] {μ : Measure S} [IsFiniteMeasure μ]
  {ν : Measure B} [IsFiniteMeasure ν] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {g : ℝ}
  {a : Triangulation H μ ν g}

namespace Selection
variable {r : Layout a} {s : Selection r}


structure RegularModes (s : Selection r) : Prop where
  constant : ∀ v : ComplexTest.V, ∃ z, a.domain.calculus.global z ∧
    (∀ x, a.eval.val z x = v) ∧ (∀ x, a.eval.dx z x = 0) ∧ (∀ x, a.eval.dy z x = 0)
  post : ∀ z, a.domain.calculus.global z → a.domain.lap z = g • a.domain.u z →
    ∀ L : ComplexTest.V →L[ℝ] ComplexTest.V, ∃ w, a.domain.calculus.global w ∧
      a.domain.lap w = g • a.domain.u w ∧ ∀ x, a.eval.val w x = L (a.eval.val z x)
  regular : ∀ z, a.domain.calculus.global z → a.domain.lap z = g • a.domain.u z →
    Continuous (a.eval.val z) ∧ Continuous (a.eval.dx z) ∧ Continuous (a.eval.dy z) ∧
      ∀ x b, HasDerivAt (a.eval.val z ∘ s.axes x b)
        (if b then a.eval.dy z x else a.eval.dx z x) 0

namespace RegularModes

def modes (a : Triangulation H μ ν g) : Submodule ℝ H where
  carrier := {z | a.domain.calculus.global z ∧ a.domain.lap z = g • a.domain.u z}
  zero_mem' := by simp [Calculus.global]
  add_mem' := by
    rintro z w ⟨hz,ez⟩ ⟨hw,ew⟩
    exact ⟨⟨by rw [map_add,hz.1,hw.1,add_zero],by rw [map_add,hz.2,hw.2,add_zero]⟩,
      by rw [map_add,map_add,ez,ew,smul_add]⟩
  smul_mem' := by
    rintro t z ⟨hz,ez⟩
    exact ⟨⟨by rw [map_smul,hz.1,smul_zero],by rw [map_smul,hz.2,smul_zero]⟩,
      by rw [map_smul,map_smul,ez,smul_comm]⟩

def scalar (a : Triangulation H μ ν g) : Submodule ℝ (S → ℝ) where
  carrier := {f | ∀ v : V, ∃ z ∈ modes a, ∃ c : V, ∀ x, a.eval.val z x + c = f x • v}
  zero_mem' := by
    intro v
    exact ⟨0,(modes a).zero_mem,0,by simp⟩
  add_mem' := by
    intro f k hf hk v
    obtain ⟨z,hz,c,e⟩ := hf v
    obtain ⟨w,hw,d,l⟩ := hk v
    refine ⟨z+w,(modes a).add_mem hz hw,c+d,fun x => ?_⟩
    rw [map_add,Pi.add_apply,Pi.add_apply,add_smul,←e,←l,add_add_add_comm]
  smul_mem' := by
    intro t f hf v
    obtain ⟨z,hz,c,e⟩ := hf v
    refine ⟨t • z,(modes a).smul_mem t hz,t • c,fun x => ?_⟩
    rw [map_smul,Pi.smul_apply,Pi.smul_apply,←smul_add,e,smul_smul,smul_eq_mul]

omit [TopologicalSpace S] in
theorem scalar_one : (fun _ => (1:ℝ)) ∈ scalar a := by
  intro v
  exact ⟨0,(modes a).zero_mem,v,by simp⟩

omit [TopologicalSpace S] in
theorem read {f : S → ℝ} (hf : f ∈ scalar a) :
    ∃ z ∈ modes a, ∃ p : V →L[ℝ] ℝ, ∃ d : ℝ, f = fun x => p (a.eval.val z x) + d := by
  let q := (PiLp.proj 2 (fun _ : I => ℂ) 0 : V →L[ℂ] ℂ).restrictScalars ℝ
  let p := Complex.reCLM.comp q
  let v : V := EuclideanSpace.single 0 1
  have unit : p v = 1 := by
    change ((EuclideanSpace.single (0 : I) (1:ℂ)) 0).re = 1
    simp
  obtain ⟨z,hz,c,e⟩ := hf v
  refine ⟨z,hz,p,p c,?_⟩
  funext x
  rw [←map_add,e,map_smul,unit,smul_eq_mul,mul_one]

def tests (h : s.RegularModes) : s.Variation where
  smooth := scalar a
  one := scalar_one
  continuous f hf := by
    obtain ⟨z,hz,p,d,rfl⟩ := read hf
    exact (p.continuous.comp (h.regular z hz.1 hz.2).1).add continuous_const
  diff f hf x b := by
    obtain ⟨z,hz,p,d,rfl⟩ := read hf
    have q := (h.regular z hz.1 hz.2).2.2.2 x b
    exact ((p.hasFDerivAt.comp_hasDerivAt 0 q).add_const d).differentiableAt
  regular f hf b := by
    obtain ⟨z,hz,p,d,rfl⟩ := read hf
    obtain ⟨_,cx,cy,dv⟩ := h.regular z hz.1 hz.2
    have e : (fun x => _root_.deriv ((fun y => p (a.eval.val z y) + d) ∘ s.axes x b) 0) =
        fun x => p (if b then a.eval.dy z x else a.eval.dx z x) := by
      funext x
      exact ((p.hasFDerivAt.comp_hasDerivAt 0 (dv x b)).add_const d).deriv
    rw [e]
    cases b
    · exact p.continuous.comp cx
    · exact p.continuous.comp cy

/-- A global mode plus a constant section. -/
def vector (a : Triangulation H μ ν g) (z : H) : Prop :=
  ∃ y ∈ modes a, ∃ w, z = y + w ∧ a.domain.calculus.global w ∧
    (∃ c, ∀ x, a.eval.val w x = c) ∧ (∀ x, a.eval.dx w x = 0) ∧ (∀ x, a.eval.dy w x = 0)

def sections (h : s.RegularModes) : ComplexTest.SmoothSections h.tests.tests a.eval g where
  smooth := vector a
  elliptic z hz e := by
    refine ⟨z,⟨hz,e⟩,0,(add_zero z).symm,?_,⟨0,?_⟩,?_,?_⟩ <;> simp [Calculus.global]
  component z hz p := by
    obtain ⟨y,hy,w,rfl,_,⟨c,m⟩,_,_⟩ := hz
    intro v
    obtain ⟨t,ht,et,l⟩ := h.post y hy.1 hy.2 (p.smulRight v)
    refine ⟨t,⟨ht,et⟩,p c • v,fun x => ?_⟩
    rw [Function.comp_apply,map_add,Pi.add_apply,m,map_add,add_smul,l]
    rfl
  directional z hz x b := by
    obtain ⟨y,hy,w,rfl,_,⟨c,m⟩,dx,dy⟩ := hz
    have e : a.eval.val (y+w) ∘ s.axes x b =
        fun t => (a.eval.val y ∘ s.axes x b) t + c := by
      funext t
      simp only [map_add,Function.comp_apply,Pi.add_apply,m]
    rw [show h.tests.tests.line = s.axes from rfl,e,map_add,map_add,Pi.add_apply,Pi.add_apply,
      dx,dy,add_zero,add_zero]
    exact ((h.regular y hy.1 hy.2).2.2.2 x b).add_const c
  lift v f hf := by
    obtain ⟨y,hy,c,e⟩ := hf v
    obtain ⟨w,hw,m,dx,dy⟩ := h.constant c
    refine ⟨y+w,?_,⟨y,hy,w,rfl,hw,⟨c,m⟩,dx,dy⟩,?_⟩
    · exact ⟨by rw [map_add,hy.1.1,hw.1,add_zero],by rw [map_add,hy.1.2,hw.2,add_zero]⟩
    · intro x
      rw [map_add,Pi.add_apply,m,e]

#print axioms tests
#print axioms sections
end RegularModes
end Selection
end
end Klein.Stability.Tiles.Triangulation
