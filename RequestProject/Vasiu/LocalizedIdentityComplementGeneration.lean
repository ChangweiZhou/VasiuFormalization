import RequestProject.Vasiu.OriginalIdentityComplementGeneration

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
open Scheme.Modules
local instance : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
  smoothOfRelativeDimension_isStableUnderBaseChange 1
variable {R : Type u} [CommRing R] [IsNoetherianRing R]
  (A : AbelianSchemeCore (Spec (.of R))) [SmoothOfRelativeDimension 1 A.hom]

/-- ONE original localized family and the SAME prescribed low-pole basis
sections generate the function algebra of the actual identity complement.
This does not assert that this open is affine. -/
theorem exists_localized_identityComplement_generated (s : Spec (.of R)) :
    ∃ V : (Spec (.of R)).affineOpens, s ∈ V.1 ∧
      letI : IsAffine V.1.toScheme := V.2
      let B := A.baseChange V.1.ι
      letI : SmoothOfRelativeDimension 1 B.hom := by
        change SmoothOfRelativeDimension 1 (CategoryTheory.Limits.pullback.snd A.hom V.1.ι)
        exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
          A.hom V.1.ι inferInstance
      ∃ (x : Γ((pushforward B.hom).obj (B.identityDivisorModule 2),⊤))
        (y : Γ((pushforward B.hom).obj (B.identityDivisorModule 3),⊤)),
        HasPrescribedLowPoleBases B x y ∧
        letI := B.identityComplementCoefficientAlgebra
        Algebra.adjoin Γ(V.1.toScheme,⊤)
          ({B.identityDivisorOffIdentityCoordinate 2 B.identityComplement (fun _ h => h) x,
            B.identityDivisorOffIdentityCoordinate 3 B.identityComplement (fun _ h => h) y} :
            Set Γ(B.carrier,B.identityComplement)) = ⊤ := by
  obtain ⟨V,hs,U,hpre,t,ht,hI,ξ,hξ,he,hconst,hfil,x,y,hx,hy,hbases⟩ :=
    A.exists_localized_normalized_lowPole_bases s
  let B := A.baseChange V.1.ι
  letI : IsAffine V.1.toScheme := V.2
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (CategoryTheory.Limits.pullback.snd A.hom V.1.ι)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom V.1.ι inferInstance
  exact ⟨V,hs,x,y,hbases,
    B.identityComplement_adjoin_coordinates_eq_top U hpre t ht hI ξ hξ he hconst hfil x y hx hy⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_localized_identityComplement_generated
