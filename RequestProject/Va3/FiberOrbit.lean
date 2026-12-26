import RequestProject.Va3.InvarianceTransfer
import Mathlib.RingTheory.Invariant.Profinite

/-!
# Fibres are orbits (towards `IsGood`, Va3 3.2.15 / 6.2.3)

A profinite group `G` acts on a scheme `X` over `q : X ⟶ Y` (`σ g ≫ q = q`), with `q` affine.
Assume that on the preimage of every affine open `W` of `Y`

* (continuity) every section has an open stabiliser, and
* (invariants) every section fixed by `G` is pulled back from `W`.

Then the fibres of `q` are `G`-orbits. This is Mathlib's transitivity of a profinite group on the
primes over a prime of the invariant ring (`Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite`),
translated to points through `IsAffineOpen.primeIdealOf`.
-/

noncomputable section

namespace VasiuICM.FiberOrbit

open AlgebraicGeometry CategoryTheory TopologicalSpace VasiuICM.InvarianceTransfer
open scoped Pointwise

universe u

variable {X Y : Scheme.{u}} {G : Type*} [Group G] (σ : G → (X ⟶ X)) (q : X ⟶ Y)
  (hq : ∀ g, σ g ≫ q = q) (hone : σ 1 = 𝟙 X) (hmul : ∀ a b, σ (a * b) = σ b ≫ σ a)

theorem appLE_congr {f f' : X ⟶ Y} (h : f = f') (U : Y.Opens) (V : X.Opens) (e e') :
    f.appLE U V e = f'.appLE U V e' := by
  subst h; rfl

include hmul in
theorem secMap_mul (a b : G) (W : Y.Opens) :
    secMap σ q hq (a * b) W = secMap σ q hq a W ≫ secMap σ q hq b W := by
  rw [secMap, secMap, secMap, Scheme.Hom.appLE_comp_appLE]
  exact appLE_congr (hmul a b) _ _ _ _

include hone in
theorem secMap_one (W : Y.Opens) : secMap σ q hq 1 W = 𝟙 _ := by
  rw [secMap, appLE_congr hone _ _ _ (le_refl (q ⁻¹ᵁ W))]
  exact (Category.id_comp _).trans (X.presheaf.map_id _)

/-- The left action of `G` on the sections over `q⁻¹ W`: `g • b = (σ g⁻¹)^* b`. -/
def act (W : Y.Opens) : MulSemiringAction G Γ(X, q ⁻¹ᵁ W) where
  smul g b := secMap σ q hq g⁻¹ W b
  one_smul b := by
    change secMap σ q hq 1⁻¹ W b = b
    rw [inv_one, secMap_one σ q hq hone]; rfl
  mul_smul a b x := by
    change secMap σ q hq (a * b)⁻¹ W x = secMap σ q hq a⁻¹ W (secMap σ q hq b⁻¹ W x)
    rw [mul_inv_rev, secMap_mul σ q hq hmul]; rfl
  smul_zero g := map_zero _
  smul_add g a b := map_add _ _ _
  smul_one g := map_one _
  smul_mul g a b := map_mul _ _ _

omit hq in
theorem secMap_app' (hq : ∀ g, σ g ≫ q = q) (g : G) (W : Y.Opens) (a : Γ(Y, W)) :
    secMap σ q hq g W (q.app W a) = q.app W a := by
  have h : q.app W ≫ secMap σ q hq g W = q.app W := by
    rw [secMap, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
    exact appLE_congr (hq g) _ _ _ _
  exact congrArg (fun φ => φ a) h

variable [IsAffineHom q]

include hone hmul in
/-- **Fibres are orbits.** -/
theorem exists_eq_of_eq [TopologicalSpace G] [CompactSpace G] [TotallyDisconnectedSpace G]
    [IsTopologicalGroup G]
    (hcont : ∀ W : Y.Opens, IsAffineOpen W → ∀ b : Γ(X, q ⁻¹ᵁ W),
      IsOpen {g : G | secMap σ q hq g W b = b})
    (hinv : ∀ W : Y.Opens, IsAffineOpen W → ∀ b : Γ(X, q ⁻¹ᵁ W),
      (∀ g, secMap σ q hq g W b = b) → ∃ a : Γ(Y, W), q.app W a = b)
    (x y : X) (hxy : q x = q y) : ∃ g, σ g x = y := by
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (q x)) isOpen_univ
  have hV : IsAffineOpen (q ⁻¹ᵁ W) := IsAffineHom.isAffine_preimage W hW
  have hx : x ∈ q ⁻¹ᵁ W := hxW
  have hy : y ∈ q ⁻¹ᵁ W := by change q y ∈ W; rw [← hxy]; exact hxW
  letI := act σ q hq hone hmul W
  letI : Algebra Γ(Y, W) Γ(X, q ⁻¹ᵁ W) := (q.app W).hom.toAlgebra
  letI : TopologicalSpace Γ(X, q ⁻¹ᵁ W) := ⊥
  haveI : DiscreteTopology Γ(X, q ⁻¹ᵁ W) := ⟨rfl⟩
  have hsmul : ∀ (g : G) (b : Γ(X, q ⁻¹ᵁ W)), g • b = secMap σ q hq g⁻¹ W b := fun _ _ => rfl
  haveI : SMulCommClass G Γ(Y, W) Γ(X, q ⁻¹ᵁ W) := ⟨fun g a b => by
    rw [Algebra.smul_def, Algebra.smul_def, hsmul, hsmul, map_mul]
    congr 1
    exact secMap_app' σ q hq g⁻¹ W a⟩
  haveI : ContinuousSMul G Γ(X, q ⁻¹ᵁ W) := by
    rw [continuousSMul_iff_stabilizer_isOpen]
    intro b
    have h := (hcont W hW b).preimage (continuous_inv (G := G))
    convert h using 1
    ext g
    exact Iff.rfl
  haveI : Algebra.IsInvariant Γ(Y, W) Γ(X, q ⁻¹ᵁ W) G := ⟨fun b hb => by
    obtain ⟨a, ha⟩ := hinv W hW b (fun g => by
      have := hb g⁻¹
      rwa [hsmul, inv_inv] at this)
    exact ⟨a, ha⟩⟩
  set P := hV.primeIdealOf ⟨x, hx⟩
  set Q := hV.primeIdealOf ⟨y, hy⟩
  have hunder : ∀ (z : X) (hz : z ∈ q ⁻¹ᵁ W),
      (hV.primeIdealOf ⟨z, hz⟩).asIdeal.under Γ(Y, W) = (hW.primeIdealOf ⟨q z, hz⟩).asIdeal := by
    intro z hz
    have h := IsAffineOpen.comap_primeIdealOf_appLE (f := q) W hW (q ⁻¹ᵁ W) hV le_rfl hz
    rw [← Scheme.Hom.app_eq_appLE] at h
    exact congrArg PrimeSpectrum.asIdeal h
  have hPQ : P.asIdeal.under Γ(Y, W) = Q.asIdeal.under Γ(Y, W) := by
    rw [hunder, hunder]
    congr 2
    exact Subtype.ext hxy
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (A := Γ(Y, W)) (G := G) P.asIdeal Q.asIdeal hPQ
  refine ⟨g, ?_⟩
  have hgx : (σ g) x ∈ q ⁻¹ᵁ W := preimage_le σ q hq g W hx
  have hcomap := IsAffineOpen.comap_primeIdealOf_appLE (f := σ g) (q ⁻¹ᵁ W) hV (q ⁻¹ᵁ W) hV
    (preimage_le σ q hq g W) hx
  have hz : ∀ z, (MulSemiringAction.toRingAut G Γ(X, q ⁻¹ᵁ W) g).symm z =
      secMap σ q hq g W z := by
    intro z
    change secMap σ q hq g⁻¹⁻¹ W z = _
    rw [inv_inv]
  have hQ : Q = hV.primeIdealOf ⟨(σ g) x, hgx⟩ := by
    rw [← hcomap]
    ext1
    rw [hg, Ideal.pointwise_smul_eq_comap]
    ext z
    rw [Ideal.mem_comap]
    change (MulSemiringAction.toRingAut G Γ(X, q ⁻¹ᵁ W) g).symm z ∈ P.asIdeal ↔ _
    rw [hz]
    exact Iff.rfl
  have := congrArg hV.fromSpec hQ
  rw [IsAffineOpen.fromSpec_primeIdealOf, IsAffineOpen.fromSpec_primeIdealOf] at this
  exact this.symm

end VasiuICM.FiberOrbit
