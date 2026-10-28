import RequestProject.Vasiu.AbelianSchemeNoetherianGlobalSections
import RequestProject.Vasiu.AbelianSchemeIntegralSectionMaps

/-!  Literal structural section maps over affine
opens in arbitrary locally noetherian bases. No reducedness hypothesis. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
    [SmoothOfRelativeDimension 1 A.hom] [IsLocallyNoetherian S]

theorem app_bijective_of_locallyNoetherian_affineOpen (V : S.affineOpens) :
    Function.Bijective (A.hom.app V.1) := by
  letI : IsAffine V.1.toScheme := V.2
  letI : IsLocallyNoetherian V.1.toScheme :=
    AlgebraicGeometry.isLocallyNoetherian_of_isOpenImmersion V.1.ι
  letI : IsNoetherianRing Γ(V.1.toScheme,⊤) :=
    IsLocallyNoetherian.component_noetherian ⟨⊤,isAffineOpen_top V.1.toScheme⟩
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 (A.baseChange V.1.ι).hom := by
    change SmoothOfRelativeDimension 1 (CategoryTheory.Limits.pullback.snd A.hom V.1.ι)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom V.1.ι inferInstance
  have hpb : Function.Bijective (CategoryTheory.Limits.pullback.snd A.hom V.1.ι).appTop :=
    (A.baseChange V.1.ι).appTop_bijective_of_noetherian_affine_base
  letI : IsIso (CategoryTheory.Limits.pullback.snd A.hom V.1.ι).appTop :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hpb
  have hres : IsIso (A.hom ∣_ V.1).appTop := by
    change IsIso ((CategoryTheory.Limits.pullback.snd A.hom V.1.ι).appTop ≫
      (pullbackRestrictIsoRestrict A.hom V.1).inv.appTop)
    infer_instance
  letI : IsIso (A.hom.app V.1) :=
    (morphismRestrict_appTop_isIso_iff A.hom V.1).mp hres
  exact ConcreteCategory.bijective_of_isIso (A.hom.app V.1)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.app_bijective_of_locallyNoetherian_affineOpen
