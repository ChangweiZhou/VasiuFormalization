import RequestProject.Vasiu.LocalizedOrderThreeTwoChartLocalProj
import RequestProject.Vasiu.FramedThreeSectionsLocalProjOverlap
import RequestProject.Vasiu.SchemeTwoOpenGluing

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
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- Literal local constructor readbacks of a genuine global morphism formed
from the original three sections. No over-S or embedding assertion is included. -/
def HasOrderThreeGlobalProjReadback
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (φ : A.carrier ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤))) : Prop :=
    let M := A.identityDivisorModule 3
    let s := A.identityDivisorOrderThreeSections x y
    ∃ (D : A.carrier.affineOpens) (C : A.carrier.Opens),
      A.one ⁻¹ᵁ D.1 = ⊤ ∧ D.1 ⊔ C = ⊤ ∧
      ∃ (hD : IsFrameOn (M.presheaf.map (homOfLE le_top).op (s 2)) D.1)
        (hC : IsFrameOn (Hom.app (A.unitToIdentityDivisor 3) C
          (1 : Γ(A.carrier,C))) C),
      ∃ (h0 : M.presheaf.map (homOfLE le_top).op (s 0) =
        Hom.app (A.unitToIdentityDivisor 3) C (1 : Γ(A.carrier,C))),
        D.1.ι ≫ φ = framedThreeSectionsLocalProj A.hom M s D.1 _ hD 2 rfl ∧
        C.ι ≫ φ = framedThreeSectionsLocalProj A.hom M s C _ hC 0 h0

/-- The genuine two chart maps agree by frame-coordinate rescaling and glue
to an actual scheme morphism, with the SAME chart constructor readbacks. -/
theorem exists_identityDivisor_orderThree_globalProj
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (hlocal : HasOrderThreeTwoChartLocalProj A x y) :
    ∃ φ : A.carrier ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)),
      HasOrderThreeGlobalProjReadback A x y φ := by
  obtain ⟨D,C,hpre,hcover,hD,hC,h0,φD,φC,hφD,hφC,hread⟩ := hlocal
  have hover : A.carrier.homOfLE (show D.1 ⊓ C ≤ D.1 from inf_le_left) ≫ φD =
      A.carrier.homOfLE (show D.1 ⊓ C ≤ C from inf_le_right) ≫ φC := by
    rw [hφD,hφC]
    exact framedThreeSectionsLocalProj_overlap A.hom (A.identityDivisorModule 3)
      (A.identityDivisorOrderThreeSections x y) D.1 C (D.1 ⊓ C)
      inf_le_left inf_le_right _ _ hD hC 2 0 rfl h0
  obtain ⟨φ,hφ,hunique⟩ := existsUnique_scheme_morphism_of_two_open_cover
    D.1 C hcover φD φC hover
  exact ⟨φ,D,C,hpre,hcover,hD,hC,h0,hφ.1.trans hφD,hφ.2.trans hφC⟩

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]

/-- Through every original noetherian affine-base point, the same produced
family and same prescribed x,y bases give an ACTUAL global morphism to the
native polynomial Proj. This is not yet an over-base map or an embedding. -/
theorem exists_localized_orderThree_globalProj (s : Spec (.of R)) :
    ∃ V : (Spec (.of R)).affineOpens, s ∈ V.1 ∧
      let B := A.baseChange V.1.ι
      ∃ (x : Γ((pushforward B.hom).obj (B.identityDivisorModule 2),⊤))
        (y : Γ((pushforward B.hom).obj (B.identityDivisorModule 3),⊤))
        (φ : B.carrier ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(V.1.toScheme,⊤))),
        HasPrescribedLowPoleBases B x y ∧ HasOrderThreeGlobalProjReadback B x y φ := by
  obtain ⟨V,hs,x,y,hbases,hlocal⟩ := A.exists_localized_orderThree_two_chart_localProj s
  obtain ⟨φ,hφ⟩ := (A.baseChange V.1.ι).exists_identityDivisor_orderThree_globalProj x y hlocal
  exact ⟨V,hs,x,y,φ,hbases,hφ⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_localized_orderThree_globalProj
