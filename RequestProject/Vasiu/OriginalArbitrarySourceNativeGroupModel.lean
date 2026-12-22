import RequestProject.Vasiu.OriginalNativeWeierstrassGroupModel
import RequestProject.Vasiu.OriginalArbitrarySourceNativeWeierstrassModel

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Original-only local models for the actual native Weierstrass group law.
All scheme comparisons, origins, and multiplication compatibility are produced. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore

theorem exists_local_native_weierstrass_group_model_arbitrarySource
    {S : Scheme.{u}} (A : AbelianSchemeCore S)
    [SmoothOfRelativeDimension 1 A.hom] (s : S) :
    ∃ U : S.affineOpens,
      ∃ V : (Spec (.of Γ(S,U.1))).affineOpens,
        s ∈ Set.range (V.1.ι ≫ U.2.fromSpec) ∧
        IsOpenImmersion (V.1.ι ≫ U.2.fromSpec) ∧
        letI : IsAffine V.1.toScheme := V.2
        HasNativeWeierstrassGroupModel (A.baseChange (V.1.ι ≫ U.2.fromSpec)) := by
  obtain ⟨U,V,hs,hopen,hmodel⟩ :=
    A.exists_local_pointed_native_weierstrass_model_arbitrarySource s
  refine ⟨U,V,hs,hopen,?_⟩
  letI : IsAffine V.1.toScheme := V.2
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 (A.baseChange (V.1.ι ≫ U.2.fromSpec)).hom := by
    change SmoothOfRelativeDimension 1 (pullback.snd A.hom (V.1.ι ≫ U.2.fromSpec))
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom (V.1.ι ≫ U.2.fromSpec) inferInstance
  exact nativeWeierstrassGroupModel_of_pointedNativeModel
    (A.baseChange (V.1.ι ≫ U.2.fromSpec)) hmodel

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_local_native_weierstrass_group_model_arbitrarySource
