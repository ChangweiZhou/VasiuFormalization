import RequestProject.Vasiu.NativeCyclicMiddleMatrixSourceIsoInput
import RequestProject.Vasiu.NativeCyclicMiddleMatrixHigherSections
import RequestProject.Vasiu.ClassifierNativeSourceIsoSection
import RequestProject.Vasiu.NativeCyclicMiddleMatrixNormalizedInput

/-! Actual source-group-isomorphism naturality through the first quotient,
its arbitrary middle re-marking, and its classifier-native model. -/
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

def cyclicMiddleMatrixSourceIso : (JW).family.carrier ≅ (JV).family.carrier :=
  nativeCyclicHigherSourceIso NW NV d N hd hu2 AW BW AV BV hW hV E2 hA2

def cyclicMiddleMatrixSourceGroupIso :
    Grp.mk (AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family JW)).overObj ≅
      Grp.mk (AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family JV)).overObj :=
  nativeCyclicHigherSourceGroupIso NW NV d N hd hu2 AW BW AV BV hW hV E2 hA2
local notation "c" => cyclicMiddleMatrixSourceIso R0 W V e d N he hd hu A B A' B' hb hb' E hA hB C

theorem cyclicMiddleMatrixSourceGroupIso_hom_left :
    (cyclicMiddleMatrixSourceGroupIso R0 W V e d N he hd hu A B A' B' hb hb' E hA hB C).hom.hom.hom.left = (c).hom := rfl

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSourceGroupIso
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSourceGroupIso_hom_left
