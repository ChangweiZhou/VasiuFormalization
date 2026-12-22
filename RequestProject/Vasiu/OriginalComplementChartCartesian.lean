import RequestProject.Vasiu.OriginalGlobalProjComplementReadback

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Exact inverse-image equality plus genuine open immersions certifies the
cartesian square; commutativity alone is not used as a substitute. -/
theorem isPullback_openChart_of_exact_preimage
    {X Y Z : Scheme.{u}} (g : X ⟶ Y) (j : Z ⟶ Y) [IsOpenImmersion j]
    (C : X.Opens) (γ : C.toScheme ⟶ Z)
    (hγ : γ ≫ j = C.ι ≫ g) (hpre : g ⁻¹ᵁ j.opensRange = C) :
    IsPullback γ C.ι j g := by
  apply IsOpenImmersion.isPullback γ C.ι j g hγ.symm
  simpa only [Scheme.Opens.opensRange_ι] using! hpre

namespace AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- The actual full-complement map to the literal zero-coordinate quotient
chart is precisely the target-chart base change of the SAME global factor. -/
theorem identityComplement_cubicChart_isPullback
    (F : MvPolynomial (Fin 3) Γ(S,⊤)) (hF : F.IsHomogeneous 3)
    (g : A.carrier ⟶ HomogeneousCubicScheme F hF)
    (γ : A.identityComplement.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing F hF 0)))
    (hγ : γ ≫ homogeneousCubicChartToScheme F hF 0 = A.identityComplement.ι ≫ g)
    (hpre : g ⁻¹ᵁ (homogeneousCubicSchemeι F hF ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤))
        (MvPolynomial.X (0 : Fin 3))) = A.identityComplement) :
    IsPullback γ A.identityComplement.ι (homogeneousCubicChartToScheme F hF 0) g := by
  apply isPullback_openChart_of_exact_preimage g (homogeneousCubicChartToScheme F hF 0)
    A.identityComplement γ hγ
  rw [homogeneousCubicChartToScheme_opensRange]
  exact hpre

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.AbelianSchemeCore.identityComplement_cubicChart_isPullback
