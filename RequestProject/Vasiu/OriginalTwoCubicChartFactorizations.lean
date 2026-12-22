import RequestProject.Vasiu.LocalizedMatchedFilteredProjectiveData
import RequestProject.Vasiu.OriginalFixedRelationCubicVanishing
import RequestProject.Vasiu.OriginalOffIdentityCubicVanishing
import RequestProject.Vasiu.FramedLocalCubicFactorization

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

/-- Two actual affine cubic quotient targets for ONE homogeneous polynomial,
with literal composites to restrictions of ONE global original-family map.
This is not a glued global cubic subscheme or an isomorphism assertion. -/
def HasOrderThreeCubicChartFactorizations
    (φ : A.carrier ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)))
    (a1 a2 a3 a4 a6 : Γ(S,⊤)) : Prop :=
    let F := filteredWeierstrassCubic a1 a2 a3 a4 a6
    let hF := filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6
    ∃ (D : A.carrier.affineOpens) (C : A.carrier.Opens),
      A.one ⁻¹ᵁ D.1 = ⊤ ∧ D.1 ⊔ C = ⊤ ∧
      (∀ p ∈ C, p ∉ Set.range A.one.base) ∧
      ∃ (ψD : D.1.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing F hF 2)))
        (ψC : C.toScheme ⟶ Spec (.of (HomogeneousCubicChartRing F hF 0))),
        ψD ≫ homogeneousCubicChartToBasicOpen F hF 2 ≫
          (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤))
            (MvPolynomial.X 2)).ι = D.1.ι ≫ φ ∧
        ψC ≫ homogeneousCubicChartToBasicOpen F hF 0 ≫
          (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤))
            (MvPolynomial.X 0)).ι = C.ι ≫ φ

variable [SmoothOfRelativeDimension 1 A.hom]

/-- Fixed original section coefficients give BOTH actual quotient-chart
factorizations, retaining the supported charts from the same global map. -/
theorem identityDivisor_two_cubic_chart_factorizations
    (O : A.carrier.affineOpens) (t : Γ(A.carrier,O.1))
    (ht : t ∈ nonZeroDivisors Γ(A.carrier,O.1))
    (ξ : ∀ n : ℕ, Γ((A.one.ker ^ n).toModules,O.1))
    (hξ : ∀ n, IsFrameOn (ξ n) O.1)
    (he : ∀ n, Hom.app (A.one.ker ^ n).toModulesι O.1 (ξ n) = t^n)
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤))
    (a1 a2 a3 a4 a6 : Γ(S,⊤))
    (hrel : A.IdentityDivisorFilteredRelation x y a1 a2 a3 a4 a6)
    (φ : A.carrier ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)))
    (hφ : HasOrderThreeSupportedGlobalProjReadback A O.1 x y φ) :
    HasOrderThreeCubicChartFactorizations A φ a1 a2 a3 a4 a6 := by
  let F := filteredWeierstrassCubic a1 a2 a3 a4 a6
  let hF := filteredWeierstrassCubic_homogeneous a1 a2 a3 a4 a6
  let M := A.identityDivisorModule 3
  let s := A.identityDivisorOrderThreeSections x y
  obtain ⟨D,C,hDO,hpre,hcover,hoff,hD,hC,h0,hφD,hφC⟩ := hφ
  have hzO := A.identityDivisor_dualFrame_cubic_vanishing_of_filtered_relation
    O t ht ξ hξ he x y a1 a2 a3 a4 a6 hrel
  obtain ⟨ψD,hψD⟩ := framedThreeSectionsLocalProj_factors_cubic_on_subopen
    A.hom M s hDO (dualFrame (ξ 3) (hξ 3)) (isFrameOn_dualFrame (ξ 3) (hξ 3))
    _ hD 2 rfl F hF hzO
  have hzC := A.identityDivisor_offIdentity_native_cubic_vanishing
    C hoff x y a1 a2 a3 a4 a6 hrel
  obtain ⟨ψC,hψC⟩ := framedThreeSectionsLocalProj_factors_cubic_on_subopen
    A.hom M s (le_refl C)
    (Hom.app (A.unitToIdentityDivisor 3) C (1 : Γ(A.carrier,C))) hC
    _ hC 0 h0 F hF hzC
  exact ⟨D,C,hpre,hcover,hoff,ψD,ψC,hψD.trans hφD.symm,hψC.trans hφC.symm⟩

end VasiuICM.AbelianSchemeCore
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]

/-- Produced original local family, SAME normalized x,y/bases, SAME five
coefficients and SAME global over-base morphism, with both cubic-chart lifts.
No independently chosen coefficients or neighborhoods are identified. -/
theorem exists_localized_orderThree_two_cubic_chart_factorizations (s : Spec (.of R)) :
    ∃ V : (Spec (.of R)).affineOpens, s ∈ V.1 ∧
      letI : IsAffine V.1.toScheme := V.2
      let B := A.baseChange V.1.ι
      ∃ (x : Γ((pushforward B.hom).obj (B.identityDivisorModule 2),⊤))
        (y : Γ((pushforward B.hom).obj (B.identityDivisorModule 3),⊤))
        (a1 a2 a3 a4 a6 : Γ(V.1.toScheme,⊤))
        (φ : B.carrier ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(V.1.toScheme,⊤))),
        HasPrescribedLowPoleBases B x y ∧
        HasOrderThreeGlobalProjReadback B x y φ ∧
        φ ≫ threeProjectiveSpaceOverAffine V.1.toScheme = B.hom ∧
        HasOrderThreeCubicChartFactorizations B φ a1 a2 a3 a4 a6 := by
  obtain ⟨V,hs,hdata⟩ := A.exists_localized_matched_filtered_projective_data s
  let B := A.baseChange V.1.ι
  letI : IsAffine V.1.toScheme := V.2
  obtain ⟨hsm,O,hpre,t,ht,hI,ξ,hξ,he,x,y,hbases,hx,hy,
    a1,a2,a3,a4,a6,hrel,φ,hφ,hover⟩ := hdata
  letI : SmoothOfRelativeDimension 1 B.hom := hsm
  exact ⟨V,hs,x,y,a1,a2,a3,a4,a6,φ,hbases,
    HasOrderThreeSupportedGlobalProjReadback.forget B hφ,hover,
    B.identityDivisor_two_cubic_chart_factorizations
      O t ht ξ hξ he x y a1 a2 a3 a4 a6 hrel φ hφ⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.identityDivisor_two_cubic_chart_factorizations
#print axioms VasiuICM.AbelianSchemeCore.exists_localized_orderThree_two_cubic_chart_factorizations
