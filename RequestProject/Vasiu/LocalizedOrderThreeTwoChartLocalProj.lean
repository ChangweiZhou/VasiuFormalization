import RequestProject.Vasiu.OriginalDivisorTwoChartLocalProj
import RequestProject.Vasiu.LocalizedNormalizedLowPoleBases

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)

/-- Actual normalized chart maps, with their literal constructor equalities
and all coordinate readbacks. This does not include an overlap gluing claim. -/
def HasOrderThreeTwoChartLocalProj
    (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
    (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤)) : Prop :=
    let M := A.identityDivisorModule 3
    let s := A.identityDivisorOrderThreeSections x y
    ∃ (D : A.carrier.affineOpens) (C : A.carrier.Opens),
      A.one ⁻¹ᵁ D.1 = ⊤ ∧ D.1 ⊔ C = ⊤ ∧
      ∃ (hD : IsFrameOn (M.presheaf.map (homOfLE le_top).op (s 2)) D.1)
        (hC : IsFrameOn (Hom.app (A.unitToIdentityDivisor 3) C
          (1 : Γ(A.carrier,C))) C),
      ∃ (h0 : M.presheaf.map (homOfLE le_top).op (s 0) =
        Hom.app (A.unitToIdentityDivisor 3) C (1 : Γ(A.carrier,C))),
      ∃ (φ : D.1.toScheme ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)))
        (ψ : C.toScheme ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤))),
        φ = framedThreeSectionsLocalProj A.hom M s D.1 _ hD 2 rfl ∧
        ψ = framedThreeSectionsLocalProj A.hom M s C _ hC 0 h0 ∧
        (∀ i : Fin 3, φ ⁻¹ᵁ Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)) (MvPolynomial.X i) =
          D.1.toScheme.basicOpen (framedThreeSectionCoordinates M s D.1
            (M.presheaf.map (homOfLE le_top).op (s 2)) hD i)) ∧
        (∀ i : Fin 3, ψ ⁻¹ᵁ Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)) (MvPolynomial.X i) =
          C.toScheme.basicOpen (framedThreeSectionCoordinates M s C
            (Hom.app (A.unitToIdentityDivisor 3) C (1 : Γ(A.carrier,C))) hC i)) ∧
        framedThreeSectionCoordinates M s D.1
          (M.presheaf.map (homOfLE le_top).op (s 2)) hD 2 = 1 ∧
        framedThreeSectionCoordinates M s C
          (Hom.app (A.unitToIdentityDivisor 3) C (1 : Γ(A.carrier,C))) hC 0 = 1

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]

/-- On the same localization as the normalized low-pole bases, produce two
actual projective chart maps. No supplied section, frame, or map is an input. -/
theorem exists_localized_orderThree_two_chart_localProj (s : Spec (.of R)) :
    ∃ V : (Spec (.of R)).affineOpens, s ∈ V.1 ∧
      let B := A.baseChange V.1.ι
      ∃ (x : Γ((pushforward B.hom).obj (B.identityDivisorModule 2),⊤))
        (y : Γ((pushforward B.hom).obj (B.identityDivisorModule 3),⊤)),
        HasPrescribedLowPoleBases B x y ∧ HasOrderThreeTwoChartLocalProj B x y := by
  obtain ⟨V,hs,O,hpre,t,ht,hI,ξ,hξ,himage,hconst,hfiltration,x,y,hx,hy,hbases⟩ :=
    A.exists_localized_normalized_lowPole_bases s
  let B := A.baseChange V.1.ι
  letI : IsAffine V.1.toScheme := V.2
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (CategoryTheory.Limits.pullback.snd A.hom V.1.ι)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom V.1.ι inferInstance
  obtain ⟨D,C,hDO,hDpre,hcover,hdata⟩ :=
    B.exists_identityDivisor_orderThree_two_chart_localProj O hpre (ξ 3) (hξ 3) x y hy
  exact ⟨V,hs,x,y,hbases,D,C,hDpre,hcover,hdata⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_localized_orderThree_two_chart_localProj
