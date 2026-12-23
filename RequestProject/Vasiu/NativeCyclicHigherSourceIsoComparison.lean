import RequestProject.Vasiu.NativeCyclicHigherSourceIsoFactor
import RequestProject.Vasiu.EpiSourceIsoQuotientComparison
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
theorem nativeCyclicHigherSourceIso_inverseSection :
    schemeHomOverToOverHom A' ≫ E.inv.hom.hom = schemeHomOverToOverHom A := by
  apply Over.OverMorphism.ext
  change A'.val ≫ (ec).inv = A.val
  apply (cancel_mono (ec).hom).mp
  simp only [Category.assoc,(ec).inv_hom_id,Category.comp_id]
  exact (congrArg (fun f => f.left) hA).symm

theorem nativeCyclicHigherSourceIso_source_epi : Epi (qW).left := by
  have hqW := nativeCyclicHigherMarkedHom_finiteEtale_surjective W d N hd hu A B hb
  letI : Etale (qW).left := hqW.2.1
  letI : Surjective (qW).left := hqW.2.2
  exact Flat.epi_of_flat_of_surjective _

theorem nativeCyclicHigherSourceIso_inverseCarrier :
    (CommGroupSchemeOver.groupObjectIsoCarrier GV GW E.symm).hom = (ec).inv := rfl

include hA in
theorem nativeCyclicHigherSourceIso_inverseKernel :
    schemeHomOverToOverHom (nativeCyclicHigherKernelFirst V N A') ≫ E.inv.hom.hom =
      schemeHomOverToOverHom (nativeCyclicHigherKernelFirst W N A) := by
  simp only [nativeCyclicHigherKernelFirst,CommGroupSchemeOver.toAnthropicRelativeGroupLaw_nsmul,
    MonObj.pow_comp,nativeCyclicHigherSourceIso_inverseSection W V A A' E hA]

-- Mathlib v4.31: unifying the kernel hypothesis needs more unfolding.
set_option maxHeartbeats 1000000 in
include hA in
theorem nativeCyclicHigherSourceIso_inverse_factor :
    ∃! g : (JV).family.carrier ⟶ (JW).family.carrier,
      (qV).left ≫ g = (ec).inv ≫ (qW).left := by
  have hk : schemeHomOverToOverHom (nativeCyclicHigherKernelFirst V N A') ≫
      (E.inv.hom.hom ≫ qW) = 1 := by
    rw [←Category.assoc,nativeCyclicHigherSourceIso_inverseKernel W V N A A' E hA,
      nativeCyclicHigherMarkedHom_first_killed]
  exact nativeCyclicHigherMarkedHom_generator_descent V d N hd hu A' B' hb'
    (E.inv.hom.hom ≫ qW).left
    ((GV).sectionTranslation_comp_of_killed (JW).family.toCommGroupSchemeOver
      (E.inv.hom.hom ≫ qW) (nativeCyclicHigherKernelFirst V N A') hk)

include hA in
theorem nativeCyclicHigherSourceIso_exists :
    ∃ c : (JW).family.carrier ≅ (JV).family.carrier,
      (qW).left ≫ c.hom = (ec).hom ≫ (qV).left ∧
      (qV).left ≫ c.inv = (ec).inv ≫ (qW).left := by
  letI : Epi (qW).left := nativeCyclicHigherSourceIso_source_epi W d N hd hu A B hb
  letI : Epi (qV).left := nativeCyclicHigherSourceIso_source_epi V d N hd hu A' B' hb'
  exact exists_iso_of_sourceIso_quotientFactors (qW).left (qV).left ec
    (nativeCyclicHigherSourceIso_factor W V d N hd hu A B A' B' hb hb' E hA)
    (nativeCyclicHigherSourceIso_inverse_factor W V d N hd hu A B A' B' hb hb' E hA)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherSourceIso_exists
