import Mathlib.RingTheory.Localization.Away.Basic
import RequestProject.Conditional.LocalizationBaseRestriction

#check IsLocalization.ringHom_ext
-- `IsLocalization.ringHom_ext_iff` is absent in pinned Mathlib.
-- `Localization.ringHom_ext` is absent in pinned Mathlib.
#check Localization.induction_on
#check AlgEquiv.ofRingEquiv
#check AlgEquiv.restrictScalars
#check IsScalarTower.algebraMap_apply
#check IsScalarTower.of_algebraMap_eq'
#check Localization.awayMap

#print axioms VasiuICM.Conditional.localizationBaseMap_comp_equiv
#print axioms VasiuICM.Conditional.AlgEquiv.restrictScalarsLocalizationOfTower
