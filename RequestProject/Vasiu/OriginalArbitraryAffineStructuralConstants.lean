import RequestProject.Vasiu.OriginalArbitraryRingStructuralConstants
import RequestProject.Vasiu.AbelianSchemeNoetherianAffineSectionMaps

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Literal structural constants on every affine open of an arbitrary base.
There is no reducedness, noetherianity or flat coefficient extension premise. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.AbelianSchemeCore
variable {S : Scheme.{u}} (A : AbelianSchemeCore S)
  [SmoothOfRelativeDimension 1 A.hom]

theorem appTop_bijective_of_arbitrary_affine_base [IsAffine S] :
    Function.Bijective A.hom.appTop := by
  let g := S.isoSpec.inv
  let C := A.baseChange g
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 C.hom := by
    change SmoothOfRelativeDimension 1 (pullback.snd A.hom g)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1) A.hom g inferInstance
  letI : IsIso C.hom.appTop :=
    (ConcreteCategory.isIso_iff_bijective _).mpr C.appTop_bijective_of_arbitrary_ring
  have hsquare : A.hom.appTop ≫ (pullback.fst A.hom g).appTop =
      g.appTop ≫ C.hom.appTop := by
    rw [← Scheme.Hom.comp_appTop,← Scheme.Hom.comp_appTop]
    exact congrArg Scheme.Hom.appTop (pullback.condition (f := A.hom) (g := g))
  have hh : IsIso (A.hom.appTop ≫ (pullback.fst A.hom g).appTop) := by
    rw [hsquare]
    infer_instance
  letI : IsIso A.hom.appTop := (isIso_comp_right_iff _ _).mp hh
  exact ConcreteCategory.bijective_of_isIso A.hom.appTop

theorem app_bijective_of_arbitrary_base_affineOpen (V : S.affineOpens) :
    Function.Bijective (A.hom.app V.1) := by
  letI : IsAffine V.1.toScheme := V.2
  letI : MorphismProperty.IsStableUnderBaseChange (@SmoothOfRelativeDimension 1) :=
    smoothOfRelativeDimension_isStableUnderBaseChange 1
  letI : SmoothOfRelativeDimension 1 (A.baseChange V.1.ι).hom := by
    change SmoothOfRelativeDimension 1 (pullback.snd A.hom V.1.ι)
    exact MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension 1)
      A.hom V.1.ι inferInstance
  have hpb : Function.Bijective (pullback.snd A.hom V.1.ι).appTop :=
    (A.baseChange V.1.ι).appTop_bijective_of_arbitrary_affine_base
  letI : IsIso (pullback.snd A.hom V.1.ι).appTop :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hpb
  have hres : IsIso (A.hom ∣_ V.1).appTop := by
    change IsIso ((pullback.snd A.hom V.1.ι).appTop ≫
      (pullbackRestrictIsoRestrict A.hom V.1).inv.appTop)
    infer_instance
  letI : IsIso (A.hom.app V.1) :=
    (morphismRestrict_appTop_isIso_iff A.hom V.1).mp hres
  exact ConcreteCategory.bijective_of_isIso (A.hom.app V.1)

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.appTop_bijective_of_arbitrary_affine_base
#print axioms VasiuICM.AbelianSchemeCore.app_bijective_of_arbitrary_base_affineOpen
