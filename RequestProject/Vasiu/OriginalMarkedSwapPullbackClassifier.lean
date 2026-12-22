import RequestProject.Vasiu.OriginalMarkedSwapPullbackReverseComparison
import RequestProject.Vasiu.OriginalMarkedClassifierProjectionBaseChange

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Classifier and arbitrary higher-section readbacks of a reverse swap
comparison, derived at symbolic families before actual-stage specialization. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open AbelianSchemeCore
variable (R : Type) [CommRing R] {T : Type} [CommRing T] [Algebra R T]
variable (M : OriginalMarkedFamily T) (phi : T →ₐ[R] T)
  (e : M.family.carrier ≅ (M.baseChange phi.toRingHom).family.carrier)
  (ho : e.hom ≫ (M.baseChange phi.toRingHom).family.hom = M.family.hom)
  (hz : M.family.one ≫ e.hom = (M.baseChange phi.toRingHom).family.one)
  (hP : M.second.val ≫ e.hom = (M.baseChange phi.toRingHom).first.val)
  (hQ : M.first.val ≫ e.hom = (M.baseChange phi.toRingHom).second.val)

include ho hz hP hQ in
theorem classifierAlgHom_swapPullback :
    classifierAlgHom R M = phi.comp (classifierAlgHom R M.swap) :=
  ((classifierAlgHom_eq_iff R M (M.swap.baseChange phi.toRingHom)).2
    ⟨e,swapPullback_reverseComparison M phi.toRingHom e ho hz hP hQ⟩).trans
      (classifierAlgHom_baseChange R M.swap phi)

include ho hz hP hQ in
theorem classifierProjectedSection_swapPullback
    (U V : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom)
    (hUV : U.val ≫ e.hom =
      (M.family.localMarkedLiftSection (Spec.map (CommRingCat.ofHom phi.toRingHom)) V).val) :
    (classifierProjectedSection R M U).val =
      Spec.map (CommRingCat.ofHom phi.toRingHom) ≫ (classifierProjectedSection R M.swap V).val :=
  (classifierProjectedSection_markedIso R M (M.swap.baseChange phi.toRingHom) e
    (swapPullback_reverseComparison M phi.toRingHom e ho hz hP hQ) U
    (M.swap.family.localMarkedLiftSection (Spec.map (CommRingCat.ofHom phi.toRingHom)) V) hUV).trans
      (classifierProjectedSection_baseChange R M.swap phi V)

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierAlgHom_swapPullback
#print axioms VasiuICM.OriginalMarkedFamily.classifierProjectedSection_swapPullback
