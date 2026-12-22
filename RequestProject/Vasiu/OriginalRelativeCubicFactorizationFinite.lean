import RequestProject.Vasiu.OriginalGlobalProjIdentityComplement
import RequestProject.Vasiu.OriginalRelativeIdentityComplementFinite
import RequestProject.Vasiu.OriginalGlobalCubicFactorizationProper

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- The SAME actual original-family factor through the global cubic is finite
over an arbitrary affine base. Actual residue-field fibres are handled by
the checked relative receiver using the exact zero-coordinate inverse image. No target smoothness or integrality is assumed. -/
theorem identityDivisor_orderThree_cubic_factorization_isFinite
    (U : A.carrier.affineOpens) (t : Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t})
    (ξ : Γ((A.one.ker ^ (3 : ℕ)).toModules,U.1)) (hξ : IsFrameOn ξ U.1)
    (he : Hom.app (A.one.ker ^ (3 : ℕ)).toModulesι U.1 ξ = t^3)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (φ : A.carrier ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3)
      Γ(S,⊤)))
    (hφ : HasOrderThreeSupportedGlobalProjReadback A U.1 x y φ)
    (F : MvPolynomial (Fin 3) Γ(S,⊤)) (hF : F.IsHomogeneous 3)
    (g : A.carrier ⟶ HomogeneousCubicScheme F hF)
    (hg : g ≫ homogeneousCubicSchemeι F hF = φ)
    (hover : φ ≫ threeProjectiveSpaceOverAffine S = A.hom) :
    IsFinite g := by
  let sY := homogeneousCubicSchemeι F hF ≫ threeProjectiveSpaceOverAffine S
  let W := homogeneousCubicSchemeι F hF ⁻¹ᵁ
    Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤))
      (MvPolynomial.X (0 : Fin 3))
  have hbase : g ≫ sY = A.hom := by
    dsimp only [sY]
    rw [← Category.assoc,hg,hover]
  have hpre : g ⁻¹ᵁ W = A.identityComplement := by
    dsimp only [W]
    rw [← Scheme.Hom.comp_preimage,hg]
    exact A.identityDivisor_orderThree_globalProj_preimage_zero U t hI ξ hξ he x y φ hφ
  exact A.isFinite_of_identityComplement_preimage sY g hbase W hpre

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_orderThree_cubic_factorization_isFinite
