import PeriodHodgeCoordinates

/-!
Geometric data in an orthonormal basis. The conjugation exchanges the
two differential types. The normalized wedge integral against a conjugate
is the Hermitian metric. The two Stokes identities give equal norms of
the derivatives and orthogonality of the Hodge decomposition.
-/
namespace Bolza.PeriodHodge
noncomputable section
set_option maxHeartbeats 1500000

theorem finiteSymmetric : FiniteDimensional ℝ Symmetric :=
  FiniteDimensional.of_finrank_pos (by rw [dimension]; decide)

structure Surface (H U V W : Type)
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup W] [Module ℝ W] where
  M : H →ₗ[ℝ] U →ₗ[ℝ] V
  eta : Fin 2 → U
  del : W →ₗ[ℝ] U
  bar : W →ₗ[ℝ] V
  mirror : U ≃ₗᵢ[ℝ] V
  conjugate : W → W
  involution : Function.Involutive conjugate
  exchange : ∀ w, mirror (del w) = bar (conjugate w)
  cup : U →ₗ[ℝ] V →ₗ[ℝ] ℂ
  metric : ∀ x, cup x (mirror x) = ((‖x‖^2 : ℝ) : ℂ)
  hermitian : ∀ x y, cup x (mirror y) = star (cup y (mirror x))
  embed : Pair →ₗ[ℝ] V
  basis : ∀ i, mirror (eta i) = embed (Pi.single i 1)
  unitary : ∀ z, ‖embed z‖^2 = ‖z 0‖^2 + ‖z 1‖^2
  dual : ∀ i z, cup (eta i) (embed z) = z i
  split : ∀ v, ∃ w z, v = bar w + embed z
  closed : ∀ w z, cup (del w) (embed z) = 0
  stokes : ∀ w z, cup (del w) (bar z) = cup (del z) (bar w)
  commute : ∀ h x y, cup x (M h y) = cup y (M h x)

namespace Surface
variable {H U V W : Type}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup W] [Module ℝ W]
    (d : Surface H U V W)

theorem unit (i : Fin 2) : ‖d.eta i‖ = 1 := by
  have a := d.metric (d.eta i)
  rw [d.basis,d.dual,Pi.single_eq_same] at a
  have e : (1 : ℝ) = ‖d.eta i‖^2 := Complex.ofReal_injective (by simpa using a)
  nlinarith only [e,norm_nonneg (d.eta i)]

theorem mirror_bar (w : W) : d.mirror (d.del (d.conjugate w)) = d.bar w := by
  rw [d.exchange,d.involution w]

theorem equal (w : W) : ‖d.del w‖ = ‖d.bar w‖ := by
  have h := d.stokes w (d.conjugate w)
  rw [← d.exchange,← d.mirror_bar w,d.metric,d.metric] at h
  rw [← d.mirror_bar w,LinearIsometryEquiv.norm_map]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective h)

theorem cross (x : U) (z : Pair) (e : d.mirror x = d.embed z) (w : W) :
    d.cup x (d.bar w) = 0 := by
  rw [← d.mirror_bar w,d.hermitian,e,d.closed,star_zero]

theorem hol (i : Fin 2) (w : W) : d.cup (d.eta i) (d.bar w) = 0 :=
  d.cross _ _ (d.basis i) w

theorem orth (w : W) (z : Pair) :
    ‖d.bar w + d.embed z‖^2 = ‖d.bar w‖^2 + ‖d.embed z‖^2 := by
  obtain ⟨x,e⟩ := d.mirror.surjective (d.embed z)
  let y := d.del (d.conjugate w)
  have f : d.mirror y = d.bar w := d.mirror_bar w
  have a := d.metric (y+x)
  rw [map_add, map_add, LinearMap.add_apply, map_add,map_add,d.metric,d.metric,
    e,f,show d.cup y (d.embed z) = 0 from d.closed _ _, d.cross _ _ e w,add_zero,zero_add,
    ← Complex.ofReal_add] at a
  rw [← f,← e,← map_add,LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map]
  exact (Complex.ofReal_injective a).symm

def extract : V →ₗ[ℝ] Pair where
  toFun v i := d.cup (d.eta i) v
  map_add' x y := by funext i; exact map_add _ _ _
  map_smul' r x := by funext i; exact map_smul _ _ _

theorem extract_embed (z : Pair) : d.extract (d.embed z) = z :=
  funext fun i => d.dual i z

theorem embed_extract {v : V} (hv : v ∈ LinearMap.range d.embed) :
    d.embed (d.extract v) = v := by
  obtain ⟨z,rfl⟩ := hv
  rw [d.extract_embed]

def pack : (Fin 2 → V) →ₗ[ℝ] Symmetric where
  toFun v := Symmetric.store (fun i => d.extract (v i))
  map_add' v w := by
    rw [← map_add]
    congr 1
    funext i
    exact map_add _ _ _
  map_smul' r v := by
    change _ = r • Symmetric.store _
    rw [← map_smul]
    congr 1
    funext i
    exact map_smul _ _ _

def col (i : Fin 2) : Symmetric →ₗ[ℝ] V := d.embed.comp (Symmetric.read i)

theorem coords (v : Fin 2 → V) (hv : ∀ i, v i ∈ LinearMap.range d.embed)
    (hs : ∀ i j, d.cup (d.eta i) (v j) = d.cup (d.eta j) (v i)) (i : Fin 2) :
    d.col i (d.pack v) = v i := by
  change d.embed (Symmetric.read i (Symmetric.store (fun j => d.extract (v j)))) = _
  rw [Symmetric.restore (fun j => d.extract (v j)) hs i,d.embed_extract (hv i)]

theorem frob (y : Symmetric) : ‖y‖^2 = ‖d.col 0 y‖^2 + ‖d.col 1 y‖^2 := by
  simp only [col,LinearMap.comp_apply,d.unitary]
  exact Symmetric.frob y

#print axioms equal
#print axioms orth
#print axioms coords
#print axioms frob
end Surface
end
end Bolza.PeriodHodge
