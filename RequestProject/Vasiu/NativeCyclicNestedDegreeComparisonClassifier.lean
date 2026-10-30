import RequestProject.Vasiu.NativeCyclicNestedDegreeComparisonMarked
import RequestProject.Vasiu.OriginalMarkedClassifierIsoProjection

noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
open scoped CategoryTheory.MonObj
namespace VasiuICM.WeierstrassCubic
open OriginalMarkedFamily
variable (R0 : Type) [CommRing R0]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [Algebra R0 R]
variable (W : WeierstrassCurve R) [W.IsElliptic]
variable (e d N : ℕ) [NeZero e] [NeZero d] [NeZero N] (he : 2 ≤ e) (hd : 2 ≤ d)
variable (hu : IsUnit ((e*(3*(d*N)) : ℕ) : R))
variable (A B : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) (projectiveCommGroupScheme W).hom)
variable (hb : (projectiveCommGroupScheme W).IsDrinfeldBasisOver (e*(3*(d*N))) (𝟙 _) A B)
open AbelianSchemeCore

theorem cyclicNestedDegreeComparisonIso_marked :
    OriginalMarkedCarrierComparison (cyclicNestedDegreeSecondFamily R0 W e d N he hd hu A B hb).family (cyclicNestedDegreeDirectFamily W e d N he hd hu A B hb).family
      (cyclicNestedDegreeSecondFamily R0 W e d N he hd hu A B hb).first (cyclicNestedDegreeSecondFamily R0 W e d N he hd hu A B hb).second (cyclicNestedDegreeDirectFamily W e d N he hd hu A B hb).first (cyclicNestedDegreeDirectFamily W e d N he hd hu A B hb).second
      (cyclicNestedDegreeComparisonIso R0 W e d N he hd hu A B hb) := by
  let G := (cyclicNestedDegreeSecondFamily R0 W e d N he hd hu A B hb).family.toCommGroupSchemeOver
  let H := (cyclicNestedDegreeDirectFamily W e d N he hd hu A B hb).family.toCommGroupSchemeOver
  let E := cyclicNestedDegreeComparisonGroupIso R0 W e d N he hd hu A B hb
  refine ⟨?_, ?_, cyclicNestedDegreeComparisonIso_marked_first R0 W e d N he hd hu A B hb,
    cyclicNestedDegreeComparisonIso_marked_second R0 W e d N he hd hu A B hb⟩
  · rw [← cyclicNestedDegreeComparisonGroupIso_hom_left]
    exact E.hom.hom.hom.w
  · rw [← cyclicNestedDegreeComparisonGroupIso_hom_left]
    exact congrArg (fun z => z.left) (IsMonHom.one_hom E.hom.hom.hom)

theorem cyclicNestedDegreeComparison_classifier :
    classifierAlgHom R0 (cyclicNestedDegreeSecondFamily R0 W e d N he hd hu A B hb) = classifierAlgHom R0 (cyclicNestedDegreeDirectFamily W e d N he hd hu A B hb) :=
  (classifierAlgHom_eq_iff R0 _ _).2
    ⟨cyclicNestedDegreeComparisonIso R0 W e d N he hd hu A B hb, cyclicNestedDegreeComparisonIso_marked R0 W e d N he hd hu A B hb⟩

theorem cyclicNestedDegreeComparison_projected_first :
    (classifierProjectedSection R0 (cyclicNestedDegreeSecondFamily R0 W e d N he hd hu A B hb) (cyclicNestedDegreeHigherFirst R0 W e d N he hd hu A B hb)).val =
      (classifierProjectedSection R0 (cyclicNestedDegreeDirectFamily W e d N he hd hu A B hb) (cyclicNestedDegreeDirectHigherFirst W e d N he hd hu A B hb)).val :=
  classifierProjectedSection_markedIso R0 (cyclicNestedDegreeSecondFamily R0 W e d N he hd hu A B hb) (cyclicNestedDegreeDirectFamily W e d N he hd hu A B hb)
    (cyclicNestedDegreeComparisonIso R0 W e d N he hd hu A B hb) (cyclicNestedDegreeComparisonIso_marked R0 W e d N he hd hu A B hb)
    (cyclicNestedDegreeHigherFirst R0 W e d N he hd hu A B hb) (cyclicNestedDegreeDirectHigherFirst W e d N he hd hu A B hb)
    (cyclicNestedDegreeComparisonIso_higher_first R0 W e d N he hd hu A B hb)

theorem cyclicNestedDegreeComparison_projected_second :
    (classifierProjectedSection R0 (cyclicNestedDegreeSecondFamily R0 W e d N he hd hu A B hb) (cyclicNestedDegreeHigherSecond R0 W e d N he hd hu A B hb)).val =
      (classifierProjectedSection R0 (cyclicNestedDegreeDirectFamily W e d N he hd hu A B hb) (cyclicNestedDegreeDirectHigherSecond W e d N he hd hu A B hb)).val :=
  classifierProjectedSection_markedIso R0 (cyclicNestedDegreeSecondFamily R0 W e d N he hd hu A B hb) (cyclicNestedDegreeDirectFamily W e d N he hd hu A B hb)
    (cyclicNestedDegreeComparisonIso R0 W e d N he hd hu A B hb) (cyclicNestedDegreeComparisonIso_marked R0 W e d N he hd hu A B hb)
    (cyclicNestedDegreeHigherSecond R0 W e d N he hd hu A B hb) (cyclicNestedDegreeDirectHigherSecond W e d N he hd hu A B hb)
    (cyclicNestedDegreeComparisonIso_higher_second R0 W e d N he hd hu A B hb)

end VasiuICM.WeierstrassCubic
#print axioms VasiuICM.WeierstrassCubic.cyclicNestedDegreeComparison_classifier
#print axioms VasiuICM.WeierstrassCubic.cyclicNestedDegreeComparison_projected_first
#print axioms VasiuICM.WeierstrassCubic.cyclicNestedDegreeComparison_projected_second
