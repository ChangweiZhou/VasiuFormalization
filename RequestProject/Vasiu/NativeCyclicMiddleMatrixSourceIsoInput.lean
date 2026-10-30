import RequestProject.Vasiu.NativeCyclicMiddleMatrixSourceMarkedIso
import RequestProject.Vasiu.ClassifierNativeSourceIsoCarrier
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
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2≤e)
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
local notation "E1" => cyclicMiddleMatrixSourceMarkedIso W V e d N he hu A B A' B' hb hb' E hA C

def cyclicMiddleMatrixSourceNativeIso :
    Grp.mk (projectiveCommGroupScheme (cyclicMiddleMatrixNativeCurve R0 W e d N he hu A B hb C)).overObj ≅
      Grp.mk (projectiveCommGroupScheme (cyclicMiddleMatrixNativeCurve R0 V e d N he hu A' B' hb' C)).overObj :=
  classifierNativeSourceGroupIso R0 MW MV E1
local notation "E2" => cyclicMiddleMatrixSourceNativeIso R0 W V e d N he hu A B A' B' hb hb' E hA C

include hB in
theorem cyclicMiddleMatrixSourceNativeIso_first :
    schemeHomOverToOverHom (cyclicMiddleMatrixNativeFirst R0 W e d N he hu A B hb C) ≫ (E2).hom.hom.hom =
      schemeHomOverToOverHom (cyclicMiddleMatrixNativeFirst R0 V e d N he hu A' B' hb' C) :=
by
  have hm := congrArg (fun z => z.left)
    (cyclicMiddleMatrixSourceIso_middle_first W V e d N he hu A B A' B' hb hb' E hA hB C)
  change (UW).val ≫ (E1).hom.hom.hom.left = (UV).val at hm
  apply Over.OverMorphism.ext
  change ((UW).val ≫ (classifierNativeIso R0 MW).hom) ≫
    (classifierNativeSourceGroupIso R0 MW MV E1).hom.hom.hom.left =
      (UV).val ≫ (classifierNativeIso R0 MV).hom
  rw [classifierNativeSourceGroupIso_hom_left, Category.assoc,
    (classifierNativeIso R0 MW).hom_inv_id_assoc, ←Category.assoc, hm]

include hB in
theorem cyclicMiddleMatrixSourceNativeIso_second :
    schemeHomOverToOverHom (cyclicMiddleMatrixNativeSecond R0 W e d N he hu A B hb C) ≫ (E2).hom.hom.hom =
      schemeHomOverToOverHom (cyclicMiddleMatrixNativeSecond R0 V e d N he hu A' B' hb' C) :=
by
  have hm := congrArg (fun z => z.left)
    (cyclicMiddleMatrixSourceIso_middle_second W V e d N he hu A B A' B' hb hb' E hA hB C)
  change (VW).val ≫ (E1).hom.hom.hom.left = (VV).val at hm
  apply Over.OverMorphism.ext
  change ((VW).val ≫ (classifierNativeIso R0 MW).hom) ≫
    (classifierNativeSourceGroupIso R0 MW MV E1).hom.hom.hom.left =
      (VV).val ≫ (classifierNativeIso R0 MV).hom
  rw [classifierNativeSourceGroupIso_hom_left, Category.assoc,
    (classifierNativeIso R0 MW).hom_inv_id_assoc, ←Category.assoc, hm]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSourceNativeIso_first
#print axioms VasiuICM.WeierstrassCubic.cyclicMiddleMatrixSourceNativeIso_second
