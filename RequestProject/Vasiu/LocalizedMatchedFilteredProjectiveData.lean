import RequestProject.Vasiu.OriginalSupportedGlobalProj
import RequestProject.Vasiu.OriginalFilteredRelationRestriction

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
attribute [local instance] MvPolynomial.gradedAlgebra

/-- One genuinely matched package: same family, original Cartier chart and
frames, same normalized x,y and prescribed bases, same five coefficients of
the actual filtered relation, and a global over-base map with supported
chart readbacks. This does not assert cubic factorization or immersion. -/
def HasMatchedFilteredProjectiveData {S : Scheme.{u}} [IsAffine S]
    (A : AbelianSchemeCore S) : Prop :=
  ∃ hsm : SmoothOfRelativeDimension 1 A.hom,
    letI : SmoothOfRelativeDimension 1 A.hom := hsm
    ∃ (O : A.carrier.affineOpens) (hpre : A.one ⁻¹ᵁ O.1 = ⊤)
      (t : Γ(A.carrier,O.1)), t ∈ nonZeroDivisors Γ(A.carrier,O.1) ∧
      A.one.ker.ideal O = Ideal.span {t} ∧
      ∃ ξ : ∀ n : ℕ, Γ((A.one.ker ^ n).toModules,O.1),
        (∀ n, IsFrameOn (ξ n) O.1) ∧
        (∀ n, Hom.app (A.one.ker ^ n).toModulesι O.1 (ξ n) = t^n) ∧
        ∃ (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
          (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤)),
          HasPrescribedLowPoleBases A x y ∧
          A.identityDivisorLeadingCoefficient 2 O ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 2) x = 1 ∧
          A.identityDivisorLeadingCoefficient 3 O ⟨⊤,isAffineOpen_top S⟩ le_top hpre (ξ 3) y = 1 ∧
          ∃ a1 a2 a3 a4 a6 : Γ(S,⊤),
            A.IdentityDivisorFilteredRelation x y a1 a2 a3 a4 a6 ∧
            ∃ φ : A.carrier ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 3) Γ(S,⊤)),
              HasOrderThreeSupportedGlobalProjReadback A O.1 x y φ ∧
              φ ≫ threeProjectiveSpaceOverAffine S = A.hom

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]

/-- All original geometric and coefficient data are produced on ONE chosen
affine base neighborhood. No independent neighborhood or coefficient choices
are silently identified, and the complement support condition is preserved. -/
theorem exists_localized_matched_filtered_projective_data (s : Spec (.of R)) :
    ∃ V : (Spec (.of R)).affineOpens, s ∈ V.1 ∧
      letI : IsAffine V.1.toScheme := V.2
      HasMatchedFilteredProjectiveData (A.baseChange V.1.ι) := by
  obtain ⟨V,hs,O,hpre,t,ht,hI,ξ,hξ,he,hconst,hfiltration,x,y,hx,hy,hbases⟩ :=
    A.exists_localized_normalized_lowPole_bases s
  let B := A.baseChange V.1.ι
  letI : IsAffine V.1.toScheme := V.2
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (CategoryTheory.Limits.pullback.snd A.hom V.1.ι)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom V.1.ι inferInstance
  obtain ⟨a6,a4,a3,a2,a1,hrel⟩ := B.exists_identityDivisor_filtered_weierstrass_relation
    hconst O hpre t ht hI ξ hξ he x y hx hy
  obtain ⟨φ,hφ,hover⟩ := B.exists_identityDivisor_orderThree_supported_globalProj
    O hpre (ξ 3) (hξ 3) x y hy
  refine ⟨V,hs,?_⟩
  change HasMatchedFilteredProjectiveData B
  exact ⟨inferInstance,O,hpre,t,ht,hI,ξ,hξ,he,x,y,hbases,hx,hy,
    a1,a2,a3,a4,a6,hrel,φ,hφ,hover⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_localized_matched_filtered_projective_data
