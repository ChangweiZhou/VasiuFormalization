import RequestProject.Vasiu.FinitePresentationMapEventuallyBijective
import RequestProject.Vasiu.CanonicalAwayBaseChangeBijectivity

/-! Eventual bijectivity of the SAME canonical localized chart map, not an
arbitrary isomorphism between independently descended localization rings. -/
noncomputable section
universe u
open scoped TensorProduct
namespace VasiuICM
attribute [local instance] Algebra.TensorProduct.rightAlgebra
variable {R S B C : Type u} [CommRing R] [CommRing S] [CommRing B] [CommRing C]
variable [Algebra R S] [Algebra R B] [Algebra R C]
variable [Algebra.FinitePresentation R B] [Algebra.FinitePresentation R C]

theorem canonicalAwayMap_eventually_bijective
    (ψ : B →ₐ[R] C) (b : B) (A : Subalgebra R S) (hA : A.FG)
    (hS : Function.Bijective
      (Localization.awayMap (Algebra.TensorProduct.map ψ (AlgHom.id R S)).toRingHom
        (b ⊗ₜ[R] (1 : S)))) :
    ∃ D : Subalgebra R S, A ≤ D ∧ D.FG ∧
      Function.Bijective
        (Localization.awayMap (Algebra.TensorProduct.map ψ (AlgHom.id R D)).toRingHom
          (b ⊗ₜ[R] (1 : D))) := by
  have hleft : Function.Bijective
      (Algebra.TensorProduct.map (AlgHom.id S S) (Localization.awayMapₐ ψ b)) := by
    change Function.Bijective
      (Algebra.TensorProduct.map (AlgHom.id R S) (Localization.awayMapₐ ψ b))
    exact (canonicalAwayMap_baseChange_bijective_iff (S := S) ψ b).mpr hS
  obtain ⟨D,hAD,hD,hbij⟩ :=
    finite_presentation_map_eventually_bijective (Localization.awayMapₐ ψ b) A hA hleft
  refine ⟨D,hAD,hD,?_⟩
  apply (canonicalAwayMap_baseChange_bijective_iff (S := D) ψ b).mp
  exact hbij

end VasiuICM
#print axioms VasiuICM.canonicalAwayMap_eventually_bijective
