import RequestProject.Va3.FiberOrbit
import RequestProject.Foundations.IntegralBirationalIso

/-!
# Invariance transfer from invariant sections (the route to `IsGood`, Va3 3.2.15 / 6.2.3)

`q : X ⟶ Y` affine and universally closed, `σ i` (`i : ι`) endomorphisms over `Y`, and a profinite
group `K` acting through `τ` with `τ k = σ (e k)`. In the application `X = U`, `Y` its image in
`M/K₂'`, `ι` the stabiliser `L` of `U` in `K₂'` and `K = K₁` acting through `ϕ`.

If on the preimage of every affine open of `Y` the `K`-invariant sections are exactly the sections
pulled back from `Y`, and stabilisers of sections are open, then every `K`-invariant morphism out
of `X`, to any scheme, is invariant under every `σ i`.

`invariant_of_generic` derives the invariant-sections hypothesis from: `π`-torsion-freeness,
integrality and injectivity of `Γ(Y, W) → Γ(X, q⁻¹ W)`, `Γ(Y, W)` integrally closed in its
`π`-localization (normality of the level), and the generic statement in ring form (a `K`-invariant
section becomes pulled back after multiplication by a power of `π`).
-/

noncomputable section

namespace VasiuICM.InvarianceFromInvariants

open AlgebraicGeometry CategoryTheory TopologicalSpace VasiuICM.InvarianceTransfer

universe u

variable {X Y : Scheme.{u}} (q : X ⟶ Y) [IsAffineHom q] [UniversallyClosed q]
  {ι : Type*} (σ : ι → (X ⟶ X)) (hq : ∀ i, σ i ≫ q = q)
  {K : Type*} [Group K] [TopologicalSpace K] [CompactSpace K] [TotallyDisconnectedSpace K]
  [IsTopologicalGroup K] (τ : K → (X ⟶ X)) (hτq : ∀ k, τ k ≫ q = q) (hone : τ 1 = 𝟙 X)
  (hmul : ∀ a b, τ (a * b) = τ b ≫ τ a) (e : K → ι) (he : ∀ k, σ (e k) = τ k)
  (hcont : ∀ W : Y.Opens, IsAffineOpen W → ∀ b : Γ(X, q ⁻¹ᵁ W),
    IsOpen {k : K | secMap τ q hτq k W b = b})
  (hinv : ∀ W : Y.Opens, IsAffineOpen W → ∀ b : Γ(X, q ⁻¹ᵁ W),
    (∀ k, secMap τ q hτq k W b = b) → ∃ a : Γ(Y, W), q.app W a = b)

include hq he hcont hinv hone hmul in
/-- **Invariance transfer.** -/
theorem comp_eq {T : Scheme.{u}} (g : X ⟶ T) (hg : ∀ k, τ k ≫ g = g) (i : ι) : σ i ≫ g = g := by
  have fibK := FiberOrbit.exists_eq_of_eq τ q hτq hone hmul hcont hinv
  have hsecEq : ∀ k W, secMap σ q hq (e k) W = secMap τ q hτq k W := fun k W =>
    FiberOrbit.appLE_congr (he k) _ _ _ _
  refine comp_eq_of_forall σ (fun j => ∃ k, σ j = τ k) q hq ?_ ?_ ?_ g ?_ i
  · intro x y hxy
    obtain ⟨k, hk⟩ := fibK x y hxy
    exact ⟨e k, by rw [he]; exact hk⟩
  · intro j x
    have hqx : q x = q ((σ j) x) := by
      change q x = (σ j ≫ q) x; rw [hq j]
    obtain ⟨k, hk⟩ := fibK x ((σ j) x) hqx
    exact ⟨e k, ⟨k, he k⟩, by rw [he]; exact hk.symm⟩
  · intro W hW b hb j
    obtain ⟨a, rfl⟩ := hinv W hW b (fun k => by
      rw [← hsecEq]; exact hb (e k) ⟨k, he k⟩)
    exact secMap_app σ q hq j W a
  · rintro j ⟨k, hk⟩
    rw [hk]; exact hg k

omit [UniversallyClosed q] in
/-- The invariant-sections hypothesis from normality, integrality, torsion-freeness and the generic
statement in ring form. -/
theorem invariant_of_generic (W : Y.Opens) (πW : Γ(Y, W))
    (hint : letI := (q.app W).hom.toAlgebra; Algebra.IsIntegral Γ(Y, W) Γ(X, q ⁻¹ᵁ W))
    (hinj : Function.Injective (q.app W))
    (htors : ∀ (n : ℕ) (b : Γ(X, q ⁻¹ᵁ W)), q.app W πW ^ n * b = 0 → b = 0)
    (hclosed : ∀ x : Localization.Away πW, IsIntegral Γ(Y, W) x →
      ∃ a : Γ(Y, W), algebraMap Γ(Y, W) _ a = x)
    (b : Γ(X, q ⁻¹ᵁ W)) (hgen : ∃ (m : ℕ) (a : Γ(Y, W)), q.app W πW ^ m * b = q.app W a) :
    ∃ a : Γ(Y, W), q.app W a = b := by
  letI := (q.app W).hom.toAlgebra
  obtain ⟨m, a, hab⟩ := hgen
  exact IntegralBirational.mem_range_of_pow_mul_mem πW hinj htors hclosed b m a hab

end VasiuICM.InvarianceFromInvariants
