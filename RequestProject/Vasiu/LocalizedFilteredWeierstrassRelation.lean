import RequestProject.Vasiu.OriginalFilteredWeierstrassRelation
import RequestProject.Vasiu.LocalizedNormalizedLowPoleBases

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Module
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules

/-- Genuine native filtered Weierstrass relation, together with the literal
1,x and 1,x,y bases. Smoothness is packaged so localized statements do not
silently require a separately synthesized instance on the new family.
This proposition does not assert a projective cubic model or embedding. -/
def HasFilteredWeierstrassRelation {S : Scheme.{u}} (A : AbelianSchemeCore S) : Prop :=
  ∃ h : SmoothOfRelativeDimension 1 A.hom,
    letI : SmoothOfRelativeDimension 1 A.hom := h
    ∃ (x : Γ((pushforward A.hom).obj (A.identityDivisorModule 2),⊤))
      (y : Γ((pushforward A.hom).obj (A.identityDivisorModule 3),⊤)),
      HasPrescribedLowPoleBases A x y ∧
      ∃ a6 a4 a3 a2 a1 : Γ(S,⊤),
        A.identityDivisorBaseProduct 3 3 ⊤ y y -
          A.identityDivisorBaseProduct 2 4 ⊤ x (A.identityDivisorBaseProduct 2 2 ⊤ x x) =
        (((a6 • A.identityDivisorBaseConstants 6 ⊤ 1 +
          a4 • A.identityDivisorBaseOrderMap (show 2 ≤ 6 by omega) x) +
          a3 • A.identityDivisorBaseOrderMap (show 3 ≤ 6 by omega) y) +
          a2 • A.identityDivisorBaseOrderMap (show 4 ≤ 6 by omega)
            (A.identityDivisorBaseProduct 2 2 ⊤ x x)) +
          a1 • A.identityDivisorBaseOrderMap (show 5 ≤ 6 by omega)
            (A.identityDivisorBaseProduct 2 3 ⊤ x y)

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]

/-- Through every original base point there is an actual affine localization
whose original positive-divisor sections satisfy the filtered relation.
There are no supplied section, basis, Cartier-chart or comparison premises. -/
theorem exists_localized_filtered_weierstrass_relation (s : Spec (.of R)) :
    ∃ V : (Spec (.of R)).affineOpens, s ∈ V.1 ∧
      HasFilteredWeierstrassRelation (A.baseChange V.1.ι) := by
  obtain ⟨V,hs,O,hpre,t,ht,hI,ξ,hξ,he,hconst,hfiltration,x,y,hx,hy,hb⟩ :=
    A.exists_localized_normalized_lowPole_bases s
  let B := A.baseChange V.1.ι
  letI : IsAffine V.1.toScheme := V.2
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (CategoryTheory.Limits.pullback.snd A.hom V.1.ι)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom V.1.ι inferInstance
  refine ⟨V,hs,?_⟩
  change HasFilteredWeierstrassRelation B
  refine ⟨inferInstance,x,y,hb,?_⟩
  exact B.exists_identityDivisor_filtered_weierstrass_relation hconst O hpre t ht hI
    ξ hξ he x y hx hy

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_localized_filtered_weierstrass_relation
