import RequestProject.Vasiu.OriginalRelativeCubicFactorizationFinite
import RequestProject.Vasiu.GlobalCubicChartCover

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] MvPolynomial.gradedAlgebra

/-- Every actual chart of the genuine cubic is affine: it is the open image
of the corresponding literal quotient spectrum. -/
theorem homogeneousCubicScheme_chart_isAffineOpen
    {R : Type u} [CommRing R] (F : MvPolynomial (Fin 3) R)
    (hF : F.IsHomogeneous 3) (j : Fin 3) :
    IsAffineOpen (homogeneousCubicSchemeι F hF ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) R) (MvPolynomial.X j)) := by
  rw [← homogeneousCubicChartToScheme_opensRange]
  exact isAffineOpen_opensRange (homogeneousCubicChartToScheme F hF j)

namespace AbelianSchemeCore
open Scheme.Modules
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- RECEIVER: finiteness, not function-algebra generation, proves affineness
of this actual inverse-image open. -/
theorem identityComplement_isAffineOpen_of_finite_preimage
    {Y : Scheme.{u}} (g : A.carrier ⟶ Y) [IsFinite g]
    (W : Y.Opens) (hW : IsAffineOpen W)
    (hpre : g ⁻¹ᵁ W = A.identityComplement) : IsAffineOpen A.identityComplement := by
  rw [← hpre]
  exact hW.preimage g

variable [IsAffine S] [SmoothOfRelativeDimension 1 A.hom]

/-- Actual original identity-complement affineness from the SAME constructed
cubic map, with finiteness and the exact chart inverse image both produced. -/
theorem identityDivisor_orderThree_identityComplement_isAffineOpen
    (U : A.carrier.affineOpens) (t : Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t})
    (ξ : Γ((A.one.ker ^ (3 : ℕ)).toModules,U.1)) (hξ : IsFrameOn ξ U.1)
    (he : Hom.app (A.one.ker ^ (3 : ℕ)).toModulesι U.1 ξ = t^3)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (φ : A.carrier ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)))
    (hφ : HasOrderThreeSupportedGlobalProjReadback A U.1 x y φ)
    (F : MvPolynomial (Fin 3) Γ(S,⊤)) (hF : F.IsHomogeneous 3)
    (g : A.carrier ⟶ HomogeneousCubicScheme F hF)
    (hg : g ≫ homogeneousCubicSchemeι F hF = φ)
    (hover : φ ≫ threeProjectiveSpaceOverAffine S = A.hom) :
    IsAffineOpen A.identityComplement := by
  letI : IsFinite g := A.identityDivisor_orderThree_cubic_factorization_isFinite
    U t hI ξ hξ he x y φ hφ F hF g hg hover
  apply A.identityComplement_isAffineOpen_of_finite_preimage g
    (homogeneousCubicSchemeι F hF ⁻¹ᵁ
      Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤))
        (MvPolynomial.X (0 : Fin 3)))
    (homogeneousCubicScheme_chart_isAffineOpen F hF 0)
  rw [← Scheme.Hom.comp_preimage,hg]
  exact A.identityDivisor_orderThree_globalProj_preimage_zero U t hI ξ hξ he x y φ hφ

end AbelianSchemeCore
end VasiuICM
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_orderThree_identityComplement_isAffineOpen
