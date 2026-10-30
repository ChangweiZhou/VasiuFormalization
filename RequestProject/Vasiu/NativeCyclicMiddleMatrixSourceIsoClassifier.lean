import RequestProject.Vasiu.NativeCyclicMiddleMatrixSourceIsoLabels
import RequestProject.Vasiu.OriginalMarkedClassifierIsoProjection
import RequestProject.Vasiu.NativeCyclicMiddleMatrixHigherSections
import RequestProject.Vasiu.ClassifierNativeSourceIsoSection
import RequestProject.Vasiu.NativeCyclicMiddleMatrixNormalizedInput

/-! The actual two-stage source-group comparison preserves the final marking,
so its original classifier and both projected higher sections agree. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
open OriginalMarkedFamily
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W V : WeierstrassCurve R) [W.IsElliptic] [V.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2≤e) (hd : 2≤d)
variable (hu : IsUnit ((e*(3*(d*N)):ℕ):R))
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (A' B' : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme V).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
variable (hb' : (projectiveCommGroupScheme V).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A' B')
variable (E : Grp.mk (projectiveCommGroupScheme W).overObj ≅ Grp.mk (projectiveCommGroupScheme V).overObj)
variable (hA : schemeHomOverToOverHom A ≫ E.hom.hom.hom=schemeHomOverToOverHom A')
variable (hB : schemeHomOverToOverHom B ≫ E.hom.hom.hom=schemeHomOverToOverHom B')
variable (C : Matrix.GeneralLinearGroup (Fin 2) (ZMod (3*(d*N))))
local notation "MW" => cyclicMiddleMatrixMarkedSource W e d N he hu A B hb C
local notation "MV" => cyclicMiddleMatrixMarkedSource V e d N he hu A' B' hb' C
local notation "UW" => cyclicMiddleMatrixFirst W e d N he hu A B hb C
local notation "VW" => cyclicMiddleMatrixSecond W e d N he hu A B hb C
local notation "UV" => cyclicMiddleMatrixFirst V e d N he hu A' B' hb' C
local notation "VV" => cyclicMiddleMatrixSecond V e d N he hu A' B' hb' C
local notation "E1" => nativeCyclicHigherSourceGroupIso W V e (d*N) he hu A B A' B' hb hb' E hA

local notation "NW" => cyclicMiddleMatrixNativeCurve R0 W e d N he hu A B hb C
local notation "NV" => cyclicMiddleMatrixNativeCurve R0 V e d N he hu A' B' hb' C
local notation "AW" => cyclicMiddleMatrixNativeFirst R0 W e d N he hu A B hb C
local notation "BW" => cyclicMiddleMatrixNativeSecond R0 W e d N he hu A B hb C
local notation "AV" => cyclicMiddleMatrixNativeFirst R0 V e d N he hu A' B' hb' C
local notation "BV" => cyclicMiddleMatrixNativeSecond R0 V e d N he hu A' B' hb' C
local notation "hW" => cyclicMiddleMatrixNative_basis R0 W e d N he hu A B hb C
local notation "hV" => cyclicMiddleMatrixNative_basis R0 V e d N he hu A' B' hb' C
local notation "hu2" => cyclicNestedDegreeNative_level_unit e d N hu
local notation "E2" => cyclicMiddleMatrixSourceNativeIso R0 W V e d N he hu A B A' B' hb hb' E hA C
local notation "hA2" => cyclicMiddleMatrixSourceNativeIso_first R0 W V e d N he hu A B A' B' hb hb' E hA hB C
local notation "hB2" => cyclicMiddleMatrixSourceNativeIso_second R0 W V e d N he hu A B A' B' hb hb' E hA hB C
local notation "JW" => cyclicMiddleMatrixSecondFamily R0 W e d N he hd hu A B hb C
local notation "JV" => cyclicMiddleMatrixSecondFamily R0 V e d N he hd hu A' B' hb' C

local notation "c" => cyclicMiddleMatrixSourceIso R0 W V e d N he hd hu A B A' B' hb hb' E hA hB C

local notation "Giso" => cyclicMiddleMatrixSourceGroupIso R0 W V e d N he hd hu A B A' B' hb hb' E hA hB C

include hA hB in
theorem cyclicMiddleMatrixSourceIso_marked :
    AbelianSchemeCore.OriginalMarkedCarrierComparison (JW).family (JV).family
      (JW).first (JW).second (JV).first (JV).second (c) := by
  refine ⟨?_, ?_,
    cyclicMiddleMatrixSourceIso_marked_first R0 W V e d N he hd hu A B A' B' hb hb' E hA hB C,
    cyclicMiddleMatrixSourceIso_marked_second R0 W V e d N he hd hu A B A' B' hb hb' E hA hB C⟩
  · rw [← cyclicMiddleMatrixSourceGroupIso_hom_left]
    exact (Giso).hom.hom.hom.w
  · rw [← cyclicMiddleMatrixSourceGroupIso_hom_left]
    exact congrArg (fun z => z.left) (IsMonHom.one_hom (Giso).hom.hom.hom)

include hA hB in
theorem cyclicMiddleMatrixSourceIso_classifier :
    OriginalMarkedFamily.classifierAlgHom R0 (JW) =
      OriginalMarkedFamily.classifierAlgHom R0 (JV) :=
  (OriginalMarkedFamily.classifierAlgHom_eq_iff R0 (JW) (JV)).2
    ⟨c, cyclicMiddleMatrixSourceIso_marked R0 W V e d N he hd hu A B A' B' hb hb' E hA hB C⟩

include hA hB in
theorem cyclicMiddleMatrixSourceIso_projected_first :
    (OriginalMarkedFamily.classifierProjectedSection R0 (JW)
      (cyclicMiddleMatrixHigherFirst R0 W e d N he hd hu A B hb C)).val =
    (OriginalMarkedFamily.classifierProjectedSection R0 (JV)
      (cyclicMiddleMatrixHigherFirst R0 V e d N he hd hu A' B' hb' C)).val :=
  OriginalMarkedFamily.classifierProjectedSection_markedIso R0 (JW) (JV) (c)
    (cyclicMiddleMatrixSourceIso_marked R0 W V e d N he hd hu A B A' B' hb hb' E hA hB C) _ _
    (cyclicMiddleMatrixSourceIso_higher_first R0 W V e d N he hd hu A B A' B' hb hb' E hA hB C)

include hA hB in
theorem cyclicMiddleMatrixSourceIso_projected_second :
    (OriginalMarkedFamily.classifierProjectedSection R0 (JW)
      (cyclicMiddleMatrixHigherSecond R0 W e d N he hd hu A B hb C)).val =
    (OriginalMarkedFamily.classifierProjectedSection R0 (JV)
      (cyclicMiddleMatrixHigherSecond R0 V e d N he hd hu A' B' hb' C)).val :=
  OriginalMarkedFamily.classifierProjectedSection_markedIso R0 (JW) (JV) (c)
    (cyclicMiddleMatrixSourceIso_marked R0 W V e d N he hd hu A B A' B' hb hb' E hA hB C) _ _
    (cyclicMiddleMatrixSourceIso_higher_second R0 W V e d N he hd hu A B A' B' hb hb' E hA hB C)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSourceIso_marked
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSourceIso_classifier
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSourceIso_projected_first
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSourceIso_projected_second
