import RequestProject.Vasiu.OriginalLocallyNoetherianDirectPointedCubicModel
import RequestProject.Vasiu.OriginalPointedEllipticCubicModel

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Original direct local Weierstrass models over any locally noetherian base,
with their actual identity and derived native ellipticity retained. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore

/-- Every point has an actual open immersion neighborhood whose DIRECT
original base change is pointed-isomorphic over that affine base to its cubic,
with unit discriminant expressed by the native IsElliptic predicate. -/
theorem exists_local_pointed_elliptic_model_of_locallyNoetherian
    {S : Scheme.{u}} [IsLocallyNoetherian S]
    (A : AbelianSchemeCore S) [SmoothOfRelativeDimension 1 A.hom] (s : S) :
    ∃ U : S.affineOpens,
      ∃ V : (Spec (.of Γ(S,U.1))).affineOpens,
        s ∈ Set.range (V.1.ι ≫ U.2.fromSpec) ∧
        IsOpenImmersion (V.1.ι ≫ U.2.fromSpec) ∧
        letI : IsAffine V.1.toScheme := V.2
        HasPointedEllipticCubicModel
          (A.baseChange (V.1.ι ≫ U.2.fromSpec)) := by
  obtain ⟨U,V,hs,hopen,hmodel⟩ :=
    A.exists_local_pointed_cubic_isomorphism_of_locallyNoetherian s
  refine ⟨U,V,hs,hopen,?_⟩
  letI : IsAffine V.1.toScheme := V.2
  let k := V.1.ι ≫ U.2.fromSpec
  let B := A.baseChange k
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 B.hom := by
    change SmoothOfRelativeDimension 1 (pullback.snd A.hom k)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom k inferInstance
  exact B.pointedEllipticCubicModel_of_pointed_model hmodel

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_local_pointed_elliptic_model_of_locallyNoetherian
