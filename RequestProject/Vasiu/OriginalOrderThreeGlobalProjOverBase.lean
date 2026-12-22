import RequestProject.Vasiu.OriginalOrderThreeGlobalProj
import RequestProject.Vasiu.ThreeCoordinatesRelativeStructure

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

/-- The actual globally glued map respects the canonical projective target
structure, by its literal framed chart readbacks. -/
theorem identityDivisor_orderThree_globalProj_over_base
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (φ : A.carrier ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)))
    (hφ : HasOrderThreeGlobalProjReadback A x y φ) :
    φ ≫ threeProjectiveSpaceOverAffine S = A.hom := by
  obtain ⟨D,C,hpre,hcover,hD,hC,h0,hφD,hφC⟩ := hφ
  have hDover : D.1.ι ≫ (φ ≫ threeProjectiveSpaceOverAffine S) = D.1.ι ≫ A.hom := by
    rw [← Category.assoc,hφD]
    exact framedThreeSectionsLocalProj_over_affine A.hom _ _ D.1 _ hD 2 rfl
  have hCover : C.ι ≫ (φ ≫ threeProjectiveSpaceOverAffine S) = C.ι ≫ A.hom := by
    rw [← Category.assoc,hφC]
    exact framedThreeSectionsLocalProj_over_affine A.hom _ _ C _ hC 0 h0
  have hover : A.carrier.homOfLE (show D.1 ⊓ C ≤ D.1 from inf_le_left) ≫
      (D.1.ι ≫ A.hom) =
      A.carrier.homOfLE (show D.1 ⊓ C ≤ C from inf_le_right) ≫ (C.ι ≫ A.hom) := by
    simp
  obtain ⟨ψ,hψ,hunique⟩ := existsUnique_scheme_morphism_of_two_open_cover
    D.1 C hcover (D.1.ι ≫ A.hom) (C.ι ≫ A.hom) hover
  exact (hunique (φ ≫ threeProjectiveSpaceOverAffine S) ⟨hDover,hCover⟩).trans
    (hunique A.hom ⟨rfl,rfl⟩).symm

end VasiuICM.AbelianSchemeCore
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]

/-- Through every original base point, SAME normalized x,y and prescribed
bases now produce a genuine morphism OVER the localized base. No embedding
or identification with a cubic hypersurface is asserted. -/
theorem exists_localized_orderThree_globalProj_over_base (s : Spec (.of R)) :
    ∃ V : (Spec (.of R)).affineOpens, s ∈ V.1 ∧
      letI : IsAffine V.1.toScheme := V.2
      let B := A.baseChange V.1.ι
      ∃ (x : Γ((pushforward B.hom).obj (B.identityDivisorModule 2),⊤))
        (y : Γ((pushforward B.hom).obj (B.identityDivisorModule 3),⊤))
        (φ : B.carrier ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(V.1.toScheme,⊤))),
        HasPrescribedLowPoleBases B x y ∧ HasOrderThreeGlobalProjReadback B x y φ ∧
          φ ≫ threeProjectiveSpaceOverAffine V.1.toScheme = B.hom := by
  obtain ⟨V,hs,x,y,φ,hbases,hφ⟩ := A.exists_localized_orderThree_globalProj s
  letI : IsAffine V.1.toScheme := V.2
  exact ⟨V,hs,x,y,φ,hbases,hφ,
    (A.baseChange V.1.ι).identityDivisor_orderThree_globalProj_over_base x y φ hφ⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_orderThree_globalProj_over_base
#print axioms VasiuICM.AbelianSchemeCore.exists_localized_orderThree_globalProj_over_base
