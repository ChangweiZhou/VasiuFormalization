import RequestProject.Vasiu.OriginalMarkedGroundClassifier
import RequestProject.Vasiu.OriginalGroundClassifierBaseChangeComparison
import RequestProject.Vasiu.OriginalMarkedCarrierComparison
import RequestProject.Vasiu.UniversalMarkedPullbackClassifier
import RequestProject.Vasiu.SpecOverNativeAlgebraMap

/-! Extend the original coefficient map from an ACTUAL extended marked model.
In the DVR application R→K is its fraction-field inclusion. The argument needs
only the native scalar tower: it constructs the integral classifier, rather
than assuming a coefficient map or a compatible classifying square.
The full integral three-basis and actual marked generic comparison remain
explicit inputs; neither is inferred merely from extended torsion sections. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NeronModelInfra
namespace VasiuICM.AbelianSchemeCore
open WeierstrassCubic StandardModularIntegralLevelThree
variable (R0 : Type) [CommRing R0]
variable {R K : Type} [CommRing R] [CommRing K]
  [Algebra R0 R] [Algebra R0 K] [Algebra R K] [IsScalarTower R0 R K]
variable (M : AbelianSchemeCore (Spec (CommRingCat.of R)))
  [SmoothOfRelativeDimension 1 M.hom]
variable (P Q : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) M.hom)
  (hb : M.toCommGroupSchemeOver.IsDrinfeldBasisOver 3 (𝟙 _) P Q)
  (h3 : IsUnit (3:R))
variable (phi : CoordinateRing R0 →ₐ[R0] K)

include hb h3 in
theorem exists_originalMarked_integralClassifier_extension
    (e : (M.baseChange (Spec.map (CommRingCat.ofHom (algebraMap R K)))).carrier ≅
      (universalMarkedPullbackObject R0 phi).carrier)
    (he : OriginalMarkedCarrierComparison
      (M.baseChange (Spec.map (CommRingCat.ofHom (algebraMap R K))))
      (universalMarkedPullbackObject R0 phi)
      (M.localMarkedLiftSection _ P) (M.localMarkedLiftSection _ Q)
      (universalMarkedPullbackFirst R0 phi) (universalMarkedPullbackSecond R0 phi) e) :
    ∃ psi : CoordinateRing R0 →ₐ[R0] R,
      (IsScalarTower.toAlgHom R0 R K).comp psi = phi ∧
      Spec.map (CommRingCat.ofHom psi.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R0 (CoordinateRing R0))) =
        Spec.map (CommRingCat.ofHom (algebraMap R0 R)) ∧
      Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫
        Spec.map (CommRingCat.ofHom psi.toRingHom) =
        Spec.map (CommRingCat.ofHom phi.toRingHom) ∧
      ∃ d : M.carrier ≅ pullback (structureMorphism (universalCurve R0))
          (Spec.map (CommRingCat.ofHom psi.toRingHom)),
        OriginalGroundMarkedUniversalComparison R0 M P Q
          (Spec.map (CommRingCat.ofHom psi.toRingHom)) d := by
  let k : R →ₐ[R0] K := IsScalarTower.toAlgHom R0 R K
  let F := originalMarkedGroundClassifier R0 M P Q hb h3
  obtain ⟨hF,d,hd⟩ := originalMarkedGroundClassifier_spec R0 M P Q hb h3
  have hphi : Spec.map (CommRingCat.ofHom phi.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R0 (CoordinateRing R0))) =
      Spec.map (CommRingCat.ofHom (algebraMap R0 K)) := by
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact phi.comp_algebraMap
  have he' : OriginalGroundMarkedUniversalComparison R0
      (M.baseChange (Spec.map (CommRingCat.ofHom k.toRingHom)))
      (M.localMarkedLiftSection _ P) (M.localMarkedLiftSection _ Q)
      (Spec.map (CommRingCat.ofHom phi.toRingHom)) e := by
    simpa only [Iso.trans_refl] using!
      originalGroundMarkedUniversalComparison_comp
        (M.baseChange (Spec.map (CommRingCat.ofHom (algebraMap R K))))
        (universalMarkedPullbackObject R0 phi)
        (M.localMarkedLiftSection _ P) (M.localMarkedLiftSection _ Q)
        (universalMarkedPullbackFirst R0 phi) (universalMarkedPullbackSecond R0 phi)
        R0 (Spec.map (CommRingCat.ofHom phi.toRingHom)) e he (Iso.refl _)
        (universalMarkedPullback_originalComparison R0 phi)
  have hgeneric : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ F =
      Spec.map (CommRingCat.ofHom phi.toRingHom) :=
    (originalGroundClassifier_baseChange_comparison R0 M P Q k F
      (Spec.map (CommRingCat.ofHom phi.toRingHom)) hF hphi d hd e he').symm
  let psi : CoordinateRing R0 →ₐ[R0] R := specOverNativeAlgHom F hF
  have hpsi : Spec.map (CommRingCat.ofHom psi.toRingHom) = F :=
    specOverNativeAlgHom_spec F hF
  have hcomp : k.comp psi = phi := by
    apply algHom_eq_of_spec_eq
    change Spec.map (CommRingCat.ofHom psi.toRingHom ≫
      CommRingCat.ofHom k.toRingHom) = _
    rw [Spec.map_comp,hpsi]
    exact hgeneric
  refine ⟨psi,hcomp,?_,?_,?_⟩
  · rw [hpsi]
    exact hF
  · rw [hpsi]
    exact hgeneric
  · rw [hpsi]
    exact ⟨d,hd⟩

end VasiuICM.AbelianSchemeCore
#print axioms VasiuICM.AbelianSchemeCore.exists_originalMarked_integralClassifier_extension
