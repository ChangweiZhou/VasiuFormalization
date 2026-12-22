import RequestProject.Vasiu.OriginalGlobalCubicFactorization
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- The actual structural map is separated. This uses only native separatedness
of Proj over its degree-zero ring, and of affine scheme morphisms. -/
instance threeProjectiveSpaceToSpec_isSeparated (R : Type u) [CommRing R] :
    IsSeparated (threeProjectiveSpaceToSpec R) := by
  unfold threeProjectiveSpaceToSpec
  infer_instance

instance threeProjectiveSpaceOverAffine_isSeparated (S : Scheme.{u}) [IsAffine S] :
    IsSeparated (threeProjectiveSpaceOverAffine S) := by
  unfold threeProjectiveSpaceOverAffine
  infer_instance

/-- The genuine cubic closed subscheme has separated structural morphism;
no reducedness, smoothness, or flatness of this cubic is required. -/
instance homogeneousCubicScheme_overAffine_isSeparated
    (S : Scheme.{u}) [IsAffine S]
    (F : MvPolynomial (Fin 3) Γ(S,⊤)) (hF : F.IsHomogeneous 3) :
    IsSeparated (homogeneousCubicSchemeι F hF ≫ threeProjectiveSpaceOverAffine S) := by
  infer_instance

namespace AbelianSchemeCore
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)

/-- Any actual factor over the base into this genuine cubic is proper, since
its composite is the original proper abelian-scheme structure morphism.
This is not a finiteness or immersion assertion. -/
theorem identityDivisor_global_cubic_factorization_isProper
    (F : MvPolynomial (Fin 3) Γ(S,⊤)) (hF : F.IsHomogeneous 3)
    (g : A.carrier ⟶ HomogeneousCubicScheme F hF)
    (hover : g ≫ (homogeneousCubicSchemeι F hF ≫
      threeProjectiveSpaceOverAffine S) = A.hom) : IsProper g := by
  letI : IsProper (g ≫ (homogeneousCubicSchemeι F hF ≫
      threeProjectiveSpaceOverAffine S)) := by
    rw [hover]
    infer_instance
  exact IsProper.of_comp g
    (homogeneousCubicSchemeι F hF ≫ threeProjectiveSpaceOverAffine S)

/-- Literal factorization and the already established projective over-base
readback suffice; no extra geometric hypothesis on the constructed map. -/
theorem identityDivisor_filtered_cubic_factorization_isProper
    (φ : A.carrier ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)))
    (a1 a2 a3 a4 a6 : Γ(S,⊤))
    (g : A.carrier ⟶ HomogeneousCubicScheme
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6))
    (hg : g ≫ homogeneousCubicSchemeι
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) = φ)
    (hφ : φ ≫ threeProjectiveSpaceOverAffine S = A.hom) : IsProper g :=
  A.identityDivisor_global_cubic_factorization_isProper _ _ g
    (A.identityDivisor_global_cubic_factorization_over_base
      φ a1 a2 a3 a4 a6 g hg hφ)

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_filtered_cubic_factorization_isProper
