import RequestProject.Vasiu.NativeCyclicHigherMarkedDescent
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
theorem nativeCyclicHigherSourceIso_kernel :
    schemeHomOverToOverHom (nativeCyclicHigherKernelFirst W N A) ≫ E.hom.hom.hom =
      schemeHomOverToOverHom (nativeCyclicHigherKernelFirst V N A') := by
  simp only [nativeCyclicHigherKernelFirst,CommGroupSchemeOver.toAnthropicRelativeGroupLaw_nsmul,
    MonObj.pow_comp,hA]

-- Mathlib v4.31: unifying the kernel hypothesis needs more unfolding.
set_option maxHeartbeats 1000000 in
include hA in
theorem nativeCyclicHigherSourceIso_factor :
    ∃! f : (JW).family.carrier ⟶ (JV).family.carrier,
      (qW).left ≫ f = (ec).hom ≫ (qV).left := by
  have hk : schemeHomOverToOverHom (nativeCyclicHigherKernelFirst W N A) ≫
      (E.hom.hom.hom ≫ qV) = 1 := by
    rw [← Category.assoc,nativeCyclicHigherSourceIso_kernel W V N A A' E hA,
      nativeCyclicHigherMarkedHom_first_killed]
  exact nativeCyclicHigherMarkedHom_generator_descent W d N hd hu A B hb
    (E.hom.hom.hom ≫ qV).left
    ((GW).sectionTranslation_comp_of_killed (JV).family.toCommGroupSchemeOver
      (E.hom.hom.hom ≫ qV) (nativeCyclicHigherKernelFirst W N A) hk)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherSourceIso_kernel
#print axioms VasiuICM.WeierstrassCubic.nativeCyclicHigherSourceIso_factor
