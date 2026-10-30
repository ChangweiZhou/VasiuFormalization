import RequestProject.Vasiu.NativeCyclicHigherSourceGroupIso
import RequestProject.Vasiu.NativeCyclicHigherImageSections
import RequestProject.Vasiu.NativeEtaleQuotientComparisonGroupIso
import RequestProject.Vasiu.EpiMutualFactorizationIso
import RequestProject.Vasiu.NativeKilledSectionTranslationInvariant
import RequestProject.Vasiu.NativeGroupObjectIsoBasisTransport

/-! Functoriality along an ACTUAL source group isomorphism, not a claimed
literal equality of Weierstrass models. Generator alignment is derived. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
variable {R : Type} [CommRing R] [IsNoetherianRing R]
variable (W V : WeierstrassCurve R) [W.IsElliptic] [V.IsElliptic]
variable (d N : ℕ) [NeZero d] [NeZero N] (hd : 2≤d)
variable (hu : IsUnit ((d*(3*N):ℕ):R))
variable (A B : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme W).hom)
variable (A' B' : SchemeHomOver (𝟙 (Spec (.of R))) (projectiveCommGroupScheme V).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (d*(3*N)) (𝟙 _) A B)
variable (hb' : (projectiveCommGroupScheme V).IsDrinfeldBasisOver (d*(3*N)) (𝟙 _) A' B')
variable (E : Grp.mk (projectiveCommGroupScheme W).overObj ≅ Grp.mk (projectiveCommGroupScheme V).overObj)
variable (hA : schemeHomOverToOverHom A ≫ E.hom.hom.hom=schemeHomOverToOverHom A')
local notation "GW" => projectiveCommGroupScheme W
local notation "GV" => projectiveCommGroupScheme V
local notation "JW" => nativeCyclicHigherMarkedFamily W d N hd hu A B hb
local notation "JV" => nativeCyclicHigherMarkedFamily V d N hd hu A' B' hb'
local notation "qW" => nativeCyclicHigherMarkedHom W d N hd hu A B hb
local notation "qV" => nativeCyclicHigherMarkedHom V d N hd hu A' B' hb'
local notation "ec" => CommGroupSchemeOver.groupObjectIsoCarrier GW GV E

local notation "c" => nativeCyclicHigherSourceIso W V d N hd hu A B A' B' hb hb' E hA

include hA in
theorem nativeCyclicHigherSourceIso_image
    (P : SchemeHomOver (𝟙 (Spec (.of R))) (GW).hom)
    (P' : SchemeHomOver (𝟙 (Spec (.of R))) (GV).hom)
    (hP : schemeHomOverToOverHom P ≫ E.hom.hom.hom=schemeHomOverToOverHom P') :
    (nativeCyclicHigherImage W d N hd hu A B hb P).val ≫ (c).hom =
      (nativeCyclicHigherImage V d N hd hu A' B' hb' P').val := by
  change (P.val ≫ (qW).left) ≫ (c).hom = P'.val ≫ (qV).left
  rw [Category.assoc,nativeCyclicHigherSourceIso_projection,←Category.assoc]
  have hpv := congrArg (fun f => f.left) hP
  change P.val ≫ (ec).hom = P'.val at hpv
  rw [hpv]

variable (hB : schemeHomOverToOverHom B ≫ E.hom.hom.hom=schemeHomOverToOverHom B')

include hA  in
theorem nativeCyclicHigherSourceIso_higher_first :
    (nativeCyclicHigherMarkedFirst W d N hd hu A B hb).val ≫ (c).hom = (nativeCyclicHigherMarkedFirst V d N hd hu A' B' hb').val := by
  rw [nativeCyclicHigherFirst_as_image,nativeCyclicHigherFirst_as_image]
  apply nativeCyclicHigherSourceIso_image W V d N hd hu A B A' B' hb hb' E hA
  exact hA

include hA hB in
theorem nativeCyclicHigherSourceIso_higher_second :
    (nativeCyclicHigherMarkedSecond W d N hd hu A B hb).val ≫ (c).hom = (nativeCyclicHigherMarkedSecond V d N hd hu A' B' hb').val := by
  rw [nativeCyclicHigherSecond_as_image,nativeCyclicHigherSecond_as_image]
  apply nativeCyclicHigherSourceIso_image W V d N hd hu A B A' B' hb hb' E hA
  simp only [CommGroupSchemeOver.toAnthropicRelativeGroupLaw_nsmul,MonObj.pow_comp,hB]

include hA  in
theorem nativeCyclicHigherSourceIso_marked_first :
    ((JW).first).val ≫ (c).hom = ((JV).first).val := by
  rw [nativeCyclicHigherMarkedFirst_as_image,nativeCyclicHigherMarkedFirst_as_image]
  apply nativeCyclicHigherSourceIso_image W V d N hd hu A B A' B' hb hb' E hA
  simp only [CommGroupSchemeOver.toAnthropicRelativeGroupLaw_nsmul,MonObj.pow_comp,hA]

include hA hB in
theorem nativeCyclicHigherSourceIso_marked_second :
    ((JW).second).val ≫ (c).hom = ((JV).second).val := by
  rw [nativeCyclicHigherMarkedSecond_as_image,nativeCyclicHigherMarkedSecond_as_image]
  apply nativeCyclicHigherSourceIso_image W V d N hd hu A B A' B' hb hb' E hA
  simp only [CommGroupSchemeOver.toAnthropicRelativeGroupLaw_nsmul,MonObj.pow_comp,hB]

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherSourceIso_higher_first
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherSourceIso_higher_second
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherSourceIso_marked_first
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherSourceIso_marked_second
