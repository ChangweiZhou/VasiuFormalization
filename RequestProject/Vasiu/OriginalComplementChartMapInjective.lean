import RequestProject.Vasiu.FilteredCubicChartZeroNormalFormInjective
import RequestProject.Vasiu.OriginalGlobalProjComplementReadback
import RequestProject.Vasiu.OriginalComplementNativeCubicChart
import RequestProject.Vasiu.CubicChartStructuralConstants
import RequestProject.Vasiu.HomogeneousCubicChartCoordinateReadback

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Injectivity of the SAME original complement chart from its actual
polynomial pole normal forms, with structural and coordinate readbacks produced. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Polynomial
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

theorem identityComplement_cubicChartOriginalSectionMap_injective_of_normalForms
    (U : A.carrier.Opens)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (a1 a2 a3 a4 a6 : Γ(S,⊤))
    (hrel : A.IdentityDivisorFilteredRelation x y a1 a2 a3 a4 a6)
    (φ : A.carrier ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)))
    (hφ : HasOrderThreeSupportedGlobalProjReadback A U x y φ)
    (g : A.carrier ⟶ HomogeneousCubicScheme
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6))
    (hg : g ≫ homogeneousCubicSchemeι
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) = φ)
    (hover : φ ≫ threeProjectiveSpaceOverAffine S = A.hom)
    (γ : A.identityComplement.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 0)))
    (hγ : γ ≫ homogeneousCubicChartToScheme
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 0 =
      A.identityComplement.ι ≫ g)
    (hind : ∀ p q : Polynomial Γ(S,⊤),
      p.eval₂ (A.hom.appLE ⊤ A.identityComplement (by simp)).hom
          (A.identityDivisorOffIdentityCoordinate 2 A.identityComplement (fun _ h => h) x) +
        q.eval₂ (A.hom.appLE ⊤ A.identityComplement (by simp)).hom
          (A.identityDivisorOffIdentityCoordinate 2 A.identityComplement (fun _ h => h) x) *
          A.identityDivisorOffIdentityCoordinate 3 A.identityComplement (fun _ h => h) y = 0 →
        p = 0 ∧ q = 0) :
    Function.Injective (cubicChartOriginalSectionMap A.identityComplement
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 0 γ) := by
  let W := A.identityComplement
  let F := filteredWeierstrassCubic a1 a2 a3 a4 a6
  let hF := filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6
  let M := A.identityDivisorModule 3
  let s := A.identityDivisorOrderThreeSections x y
  let η := Hom.app (A.unitToIdentityDivisor 3) W (1 : Γ(A.carrier,W))
  let hη := A.identityDivisor_unit_section_frame_off_identity 3 W (fun _ h => h)
  obtain ⟨h0,hφC⟩ := A.identityDivisor_globalProj_identityComplement_readback U x y φ hφ
  have hγP : γ ≫ homogeneousCubicChartToBasicOpen F hF 0 ≫
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤))
        (MvPolynomial.X 0)).ι = framedThreeSectionsLocalProj A.hom M s W η hη 0 h0 := by
    rw [← homogeneousCubicChartToScheme_fac,← Category.assoc,hγ,Category.assoc,hg]
    exact hφC
  have hz := A.identityDivisor_offIdentity_native_cubic_vanishing W (fun _ h => h)
    x y a1 a2 a3 a4 a6 hrel
  have hc := A.identityDivisor_offIdentity_native_coordinates W (fun _ h => h) x y
  have hcoords (i : Fin 3) :
      cubicChartOriginalSectionMap W F hF 0 γ (homogeneousCubicChartCoordinate F hF 0 i) =
      ![1,A.identityDivisorOffIdentityCoordinate 2 W (fun _ h => h) x,
          A.identityDivisorOffIdentityCoordinate 3 W (fun _ h => h) y] i := by
    have hr := framedCubicChart_factor_app_coordinate A.hom M s W η hη 0 h0
      F hF hz γ hγP i
    change (openRestrictionCoefficientIso W).hom
      (γ.appTop ((Scheme.ΓSpecIso (.of (HomogeneousCubicChartRing F hF 0))).inv
        (homogeneousCubicChartCoordinate F hF 0 i))) = _
    rw [hr]
    apply (openRestrictionCoefficientIso W).symm.commRingCatIsoToRingEquiv.injective
    exact congrFun hc i
  have hover' : g ≫ (homogeneousCubicSchemeι F hF ≫ threeProjectiveSpaceOverAffine S) =
      A.hom := by rw [← Category.assoc,hg,hover]
  have hC := cubicChartOriginalSectionMap_comp_constants A.hom W F hF 0 g hover' γ hγ
  apply filteredCubicChartZeroMap_injective_of_normalForms a1 a2 a3 a4 a6
    (cubicChartOriginalSectionMap W F hF 0 γ)
    (A.hom.appLE ⊤ W (by simp)).hom
    (A.identityDivisorOffIdentityCoordinate 2 W (fun _ h => h) x)
    (A.identityDivisorOffIdentityCoordinate 3 W (fun _ h => h) y)
  · intro r
    exact DFunLike.congr_fun hC r
  · simpa only [Matrix.cons_val_one] using! hcoords 1
  · simpa only [Matrix.cons_val_fin_one] using! hcoords 2
  · exact hind

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityComplement_cubicChartOriginalSectionMap_injective_of_normalForms
