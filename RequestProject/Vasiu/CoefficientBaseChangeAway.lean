import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-! Canonical localization models after coefficient extension. The source
uses the right tensor order to match native IsLocalization.tensorProduct_tensorProduct.
No descended open immersion or scheme gluing is assumed. -/
noncomputable section
universe u v w
open scoped TensorProduct
namespace VasiuICM
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {R : Type u} {S : Type v} {B : Type w}
variable [CommRing R] [CommRing S] [CommRing B] [Algebra R S] [Algebra R B]

/-- Localizing a model algebra and then extending coefficients gives the
literal localization of the extended model, with the coefficient action retained. -/
theorem exists_coefficientBaseChangeAwayEquiv (f : B) :
    ∃ E : (Localization.Away f ⊗[R] S) ≃ₐ[S]
        Localization.Away (f ⊗ₜ[R] (1 : S)),
      ∀ (b : B) (s : S),
        E ((algebraMap B (Localization.Away f) b) ⊗ₜ[R] s) =
          algebraMap (B ⊗[R] S) (Localization.Away (f ⊗ₜ[R] (1 : S)))
            (b ⊗ₜ[R] s) := by
  let φ : B ⊗[R] S →ₐ[B] Localization.Away f ⊗[R] S :=
    Algebra.TensorProduct.map (Algebra.ofId _ _) (.id _ _)
  letI := φ.toAlgebra
  have hloc : IsLocalization.Away (f ⊗ₜ[R] (1 : S))
      (Localization.Away f ⊗[R] S) := by
    have hp : Submonoid.powers (f ⊗ₜ[R] (1 : S)) =
        Algebra.algebraMapSubmonoid (B ⊗[R] S) (Submonoid.powers f) := by simp
    rw [IsLocalization.Away, hp]
    refine IsLocalization.tensorProduct_tensorProduct R S _ _ ?_
    ext
    simp [RingHom.algebraMap_toAlgebra, φ]
  letI := hloc
  let e := IsLocalization.algEquiv (Submonoid.powers (f ⊗ₜ[R] (1 : S)))
    (Localization.Away f ⊗[R] S)
    (Localization.Away (f ⊗ₜ[R] (1 : S)))
  have he (b : B) (s : S) :
      e ((algebraMap B (Localization.Away f) b) ⊗ₜ[R] s) =
        algebraMap (B ⊗[R] S) (Localization.Away (f ⊗ₜ[R] (1 : S)))
          (b ⊗ₜ[R] s) := by
    simpa [RingHom.algebraMap_toAlgebra, φ] using! e.commutes (b ⊗ₜ[R] s)
  let E : (Localization.Away f ⊗[R] S) ≃ₐ[S]
      Localization.Away (f ⊗ₜ[R] (1 : S)) :=
    { e.toRingEquiv with
      commutes' := by
        intro s
        simpa using! he 1 s }
  exact ⟨E,he⟩

end VasiuICM
#print axioms VasiuICM.exists_coefficientBaseChangeAwayEquiv
