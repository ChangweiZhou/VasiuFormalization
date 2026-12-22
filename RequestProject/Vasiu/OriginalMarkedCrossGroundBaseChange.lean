import RequestProject.Vasiu.OriginalMarkedClassifierCrossGround
import RequestProject.Vasiu.OriginalMarkedClassifierIsoProjection
import RequestProject.Vasiu.OriginalMarkedClassifierProjectionBaseChange

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Cross-ground classifier equations derived from an actual marked carrier
comparison. This is a receiver for the produced coefficient-family iso, not
an assumption of classifier naturality. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.OriginalMarkedFamily
open AbelianSchemeCore StandardModularIntegralLevelThree StandardModularUniversalProjectiveCurve
variable (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
variable {T U : Type} [CommRing T] [CommRing U]
  [Algebra R T] [Algebra R U] [Algebra S U] [IsScalarTower R S U]
variable (M : OriginalMarkedFamily T) (L : OriginalMarkedFamily U)
  (phi : T →ₐ[R] U)
  (e : L.family.carrier ≅ (M.baseChange phi.toRingHom).family.carrier)
  (he : OriginalMarkedCarrierComparison L.family (M.baseChange phi.toRingHom).family
    L.first L.second (M.baseChange phi.toRingHom).first
    (M.baseChange phi.toRingHom).second e)

include he in
theorem classifierSpec_crossGround_baseChange :
    Spec.map (CommRingCat.ofHom (classifierAlgHom S L).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (coordMap R S)) =
    Spec.map (CommRingCat.ofHom phi.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (classifierAlgHom R M).toRingHom) := by
  rw [classifierSpec_crossGround R S L]
  have hc := ((classifierAlgHom_eq_iff R L (M.baseChange phi.toRingHom)).2 ⟨e,he⟩).trans
    (classifierAlgHom_baseChange R M phi)
  rw [hc,nativeAlgHomSpec_comp]

include he in
theorem classifierProjectedSection_crossGround_baseChange
    (P : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom)
    (Q : SchemeHomOver (𝟙 (Spec (.of U))) L.family.hom)
    (hPQ : Q.val ≫ e.hom =
      (M.family.localMarkedLiftSection (Spec.map (CommRingCat.ofHom phi.toRingHom)) P).val) :
    (classifierProjectedSection S L Q).val ≫ originalUniversalCoefficientMap R S =
      Spec.map (CommRingCat.ofHom phi.toRingHom) ≫
        (classifierProjectedSection R M P).val := by
  rw [classifierProjectedSection_crossGround R S L Q]
  exact (classifierProjectedSection_markedIso R L (M.baseChange phi.toRingHom)
    e he _ _ hPQ).trans (classifierProjectedSection_baseChange R M phi P)

end VasiuICM.OriginalMarkedFamily
#print axioms VasiuICM.OriginalMarkedFamily.classifierSpec_crossGround_baseChange
#print axioms VasiuICM.OriginalMarkedFamily.classifierProjectedSection_crossGround_baseChange
