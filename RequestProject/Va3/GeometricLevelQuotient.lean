import RequestProject.Va3.FiberOrbit
import RequestProject.Va3.GeometricQuotientDescent
import RequestProject.Conditional.FiniteLevelIntegralModels

/-!
# Geometric quotients by a profinite level are finite-level quotients

For a Hecke action `ρ` of `Γ` on `X` over `S`, a subgroup `H` of `Γ` that is profinite in some
topology (compact, totally disconnected, topological group), and `q : X ⟶ Y` affine, universally
closed, surjective and `H`-invariant, injective on sections over affine opens, such that on the
preimage of every affine open

* every section has an open stabiliser in `H`, and
* every `H`-invariant section is pulled back from `Y`,

`q` is a finite-level quotient of `X` by `H` (`IsFiniteLevelQuotient`). The fibres of `q` are
`H`-orbits (`FiberOrbit.exists_eq_of_eq`), so `q` is a geometric quotient, hence categorical
(`GeometricQuotient.existsUnique_desc`).
-/

noncomputable section

namespace VasiuICM.GeometricLevelQuotient

open AlgebraicGeometry CategoryTheory TopologicalSpace VasiuICM.InvarianceTransfer
open VasiuICM.FiniteLevel

universe u v

variable {Γ : Type v} [Group Γ] {S X : Scheme.{u}} {f : X ⟶ S} (ρ : HeckeAction Γ f)
  (H : Subgroup Γ) [TopologicalSpace H] [CompactSpace H] [TotallyDisconnectedSpace H]
  [IsTopologicalGroup H] {Y : Scheme.{u}} (q : X ⟶ Y) [IsAffineHom q] [UniversallyClosed q]

/-- The action of the level on `X`. -/
def τ (k : H) : X ⟶ X := (ρ k.1).toHom

theorem τ_one : τ ρ H 1 = 𝟙 X := by
  simp [τ]

theorem τ_mul (a b : H) : τ ρ H (a * b) = τ ρ H b ≫ τ ρ H a := by
  simp [τ]

/-- **Geometric quotients by a profinite level are finite-level quotients.** -/
theorem isFiniteLevelQuotient (hqinv : ∀ γ ∈ H, (ρ γ).toHom ≫ q = q)
    (hsurj : Function.Surjective q)
    (hinj : ∀ W : Y.Opens, IsAffineOpen W → Function.Injective (q.app W))
    (hcont : ∀ W : Y.Opens, IsAffineOpen W → ∀ b : Γ(X, q ⁻¹ᵁ W),
      IsOpen {k : H | secMap (τ ρ H) q (fun k => hqinv k.1 k.2) k W b = b})
    (hinv : ∀ W : Y.Opens, IsAffineOpen W → ∀ b : Γ(X, q ⁻¹ᵁ W),
      (∀ k, secMap (τ ρ H) q (fun k => hqinv k.1 k.2) k W b = b) →
        ∃ a : Γ(Y, W), q.app W a = b) :
    IsFiniteLevelQuotient ρ H q where
  invariant := hqinv
  universal T g hg := by
    have hfib := FiberOrbit.exists_eq_of_eq (τ ρ H) q (fun k => hqinv k.1 k.2) (τ_one ρ H)
      (τ_mul ρ H) hcont hinv
    exact GeometricQuotient.existsUnique_desc q (τ ρ H) (fun k => hqinv k.1 k.2) hsurj hinj
      hfib hinv g (fun k => hg k.1 k.2)

omit [IsAffineHom q] [UniversallyClosed q] in
/-- **`q` is a geometric quotient of `X` by the profinite level `H`.** -/
def IsGeometric : Prop :=
  ∃ hqinv : ∀ γ ∈ H, (ρ γ).toHom ≫ q = q,
    IsAffineHom q ∧ UniversallyClosed q ∧ Function.Surjective q ∧
    (∀ W : Y.Opens, IsAffineOpen W → Function.Injective (q.app W)) ∧
    (∀ W : Y.Opens, IsAffineOpen W → ∀ b : Γ(X, q ⁻¹ᵁ W),
      IsOpen {k : H | secMap (τ ρ H) q (fun k => hqinv k.1 k.2) k W b = b}) ∧
    (∀ W : Y.Opens, IsAffineOpen W → ∀ b : Γ(X, q ⁻¹ᵁ W),
      (∀ k, secMap (τ ρ H) q (fun k => hqinv k.1 k.2) k W b = b) →
        ∃ a : Γ(Y, W), q.app W a = b)

omit [IsAffineHom q] [UniversallyClosed q] in
theorem IsGeometric.isFiniteLevelQuotient (h : IsGeometric ρ H q) :
    IsFiniteLevelQuotient ρ H q := by
  obtain ⟨hqinv, h1, h2, hsurj, hinj, hcont, hinv⟩ := h
  exact VasiuICM.GeometricLevelQuotient.isFiniteLevelQuotient ρ H q hqinv hsurj hinj hcont hinv

end VasiuICM.GeometricLevelQuotient
