import RequestProject.Vasiu.SameCubicGlobalIdentityIdeal
import RequestProject.Vasiu.CubicChartStructuralConstants
import RequestProject.Vasiu.CubicChartOriginalSectionMapFinite
import RequestProject.Vasiu.OriginalIdentityChartQuotient
import RequestProject.Vasiu.FiniteCubicChartSurjectivity

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra
variable {S : Scheme.{u}} [IsAffine S] (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

/-- Actual chart2 Nakayama join. Only overlap-localization surjectivity remains
an explicit input here. Literal module finiteness, source identity ideal,
structural coefficient commutation, and target cubic equation are PRODUCED. -/
theorem sameCubicChartTwo_sectionMap_surjective_of_away
    (U : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ U.1 = ⊤)
    (t : Γ(A.carrier,U.1)) (ht : t ∈ nonZeroDivisors Γ(A.carrier,U.1))
    (hI : A.one.ker.ideal U = Ideal.span {t})
    (ξ : ∀ n : ℕ, Γ((A.one.ker ^ n).toModules,U.1))
    (hξ : ∀ n, IsFrameOn (ξ n) U.1)
    (he : ∀ n, Hom.app (A.one.ker ^ n).toModulesι U.1 (ξ n) = t^n)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (hx : A.identityDivisorLeadingCoefficient 2 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 2) x = 1)
    (hy : A.identityDivisorLeadingCoefficient 3 U ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 3) y = 1)
    (a1 a2 a3 a4 a6 : Γ(S,⊤))
    (hrel : A.IdentityDivisorFilteredRelation x y a1 a2 a3 a4 a6)
    (φ : A.carrier ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)))
    (hφ : HasOrderThreeSupportedGlobalProjReadback A U.1 x y φ)
    (g : A.carrier ⟶ HomogeneousCubicScheme
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6))
    (hg : g ≫ homogeneousCubicSchemeι _ _ = φ)
    (U2 : A.carrier.affineOpens) (hU2 : A.one ⁻¹ᵁ U2.1 = ⊤)
    (γ : U2.1.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing
      (filteredWeierstrassCubic a1 a2 a3 a4 a6)
      (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2)))
    (hγ : γ ≫ homogeneousCubicChartToScheme _ _ 2 = U2.1.ι ≫ g)
    [IsFinite γ]
    (hover : g ≫ (homogeneousCubicSchemeι _ _ ≫ threeProjectiveSpaceOverAffine S) = A.hom)
    (hv : Function.Surjective (Localization.awayMap
      (cubicChartOriginalSectionMap U2.1 _ _ 2 γ)
      (homogeneousCubicChartCoordinate
        (filteredWeierstrassCubic a1 a2 a3 a4 a6)
        (filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6) 2 0))) :
    Function.Surjective (cubicChartOriginalSectionMap U2.1 _ _ 2 γ) := by
  let F := filteredWeierstrassCubic a1 a2 a3 a4 a6
  let hF := filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6
  let f := cubicChartOriginalSectionMap U2.1 F hF 2 γ
  letI := f.toAlgebra
  letI : Module.Finite (HomogeneousCubicChartRing F hF 2) Γ(A.carrier,U2.1) :=
    cubicChartOriginalSectionMap_moduleFinite U2.1 F hF 2 γ
  have hc : (algebraMap (HomogeneousCubicChartRing F hF 2) Γ(A.carrier,U2.1)).comp
      (homogeneousCubicChartConstants F hF 2) = (A.hom.appLE ⊤ U2.1 (by simp)).hom :=
    cubicChartOriginalSectionMap_comp_constants A.hom U2.1 F hF 2 g hover γ hγ
  have hcoords : homogeneousCubicChartCoordinate F hF 2 =
      ![homogeneousCubicChartCoordinate F hF 2 0,
        homogeneousCubicChartCoordinate F hF 2 1,1] := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact homogeneousCubicChartCoordinate_self F hF 2
  have hz := homogeneousCubicChart_coordinates_equation F hF 2
  rw [hcoords] at hz
  apply finiteCubicChart_algebraMap_surjective
    (homogeneousCubicChartConstants F hF 2) (A.hom.appLE ⊤ U2.1 (by simp)).hom hc
    a1 a2 a3 a4 a6 (homogeneousCubicChartCoordinate F hF 2 1)
    (homogeneousCubicChartCoordinate F hF 2 0) hz (A.one.ker.ideal U2)
  · exact A.sameCubicChartTwo_global_identity_ideal U hpre t ht hI ξ hξ he
      x y hx hy a1 a2 a3 a4 a6 hrel φ hφ g hg U2 hU2 γ hγ
  · exact A.identityChart_structural_quotient_surjective U2 hU2
  · exact hv

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.sameCubicChartTwo_sectionMap_surjective_of_away
