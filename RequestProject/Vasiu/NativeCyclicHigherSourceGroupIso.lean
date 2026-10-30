import RequestProject.Vasiu.NativeCyclicHigherSourceIsoComparison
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

include hA in
def nativeCyclicHigherSourceIso : (JW).family.carrier ≅ (JV).family.carrier := by
  exact Classical.choose (nativeCyclicHigherSourceIso_exists W V d N hd hu A B A' B' hb hb' E hA)
local notation "c" => nativeCyclicHigherSourceIso W V d N hd hu A B A' B' hb hb' E hA

include hA in
theorem nativeCyclicHigherSourceIso_projection :
    (qW).left ≫ (c).hom = (ec).hom ≫ (qV).left :=
  (Classical.choose_spec (nativeCyclicHigherSourceIso_exists W V d N hd hu A B A' B' hb hb' E hA)).1

local notation "HW" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family JW)
local notation "HV" => AbelianSchemeCore.toCommGroupSchemeOver (OriginalMarkedFamily.family JV)
include hA in
def nativeCyclicHigherSourceGroupIso : Grp.mk (HW).overObj ≅ Grp.mk (HV).overObj := by
  have hqW := nativeCyclicHigherMarkedHom_finiteEtale_surjective W d N hd hu A B hb
  letI : Etale (qW).left := hqW.2.1
  letI : Surjective (qW).left := hqW.2.2
  exact (GW).etaleQuotientComparisonGroupIso HW HV qW (E.hom.hom.hom ≫ qV) c
    (nativeCyclicHigherSourceIso_projection W V d N hd hu A B A' B' hb hb' E hA)

theorem nativeCyclicHigherSourceGroupIso_hom_left :
    (nativeCyclicHigherSourceGroupIso W V d N hd hu A B A' B' hb hb' E hA).hom.hom.hom.left = (c).hom := rfl

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherSourceGroupIso
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherSourceIso_projection
