import RequestProject.Vasiu.UniversalPrescribedThreePowerOpenCut
import RequestProject.Vasiu.UniversalThreePowerBasisFiniteEtale

/-! Finite étaleness of the SAME selected prescribed refinement over the
original coordinate base, and clopenness of its actual image in C_r. -/
set_option maxHeartbeats 200000
-- Mathlib v4.31: instance search here is slower.
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
namespace PrescribedThreePowerAlgebra
variable {R : Type} [CommRing R] {r : ℕ} (D : PrescribedThreePowerAlgebra R r)

theorem cutMap_isFinite : IsFinite D.cutMap := by
  apply (IsFinite.SpecMap_iff _).mpr
  change (algebraMap (threePowerBasisAlgebra R r).carrier D.carrier).Finite
  rw [RingHom.finite_algebraMap]
  infer_instance

theorem cutMap_range_isClopen : IsClopen (Set.range D.cutMap) := by
  letI := D.cutMap_isOpenImmersion
  letI := D.cutMap_isFinite
  exact ⟨D.cutMap.isClosedMap.isClosed_range, D.cutMap.isOpenEmbedding.isOpen_range⟩

theorem baseMap_finiteEtale : IsFinite D.baseMap ∧ Etale D.baseMap := by
  letI : IsFinite D.cutMap := D.cutMap_isFinite
  letI : IsOpenImmersion D.cutMap := D.cutMap_isOpenImmersion
  let t := Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R)
    (threePowerBasisAlgebra R r).carrier))
  letI : IsFinite t := (threePowerBasisAlgebra_finiteEtale R r).1
  letI : Etale t := (threePowerBasisAlgebra_finiteEtale R r).2
  change IsFinite (D.cutMap ≫ t) ∧ Etale (D.cutMap ≫ t)
  exact ⟨inferInstance,inferInstance⟩

theorem coefficientSpec_finiteEtale :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) D.carrier))) ∧
    Etale (Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing R) D.carrier))) := by
  rw [← D.baseMap_eq_spec]
  exact D.baseMap_finiteEtale

end PrescribedThreePowerAlgebra
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.PrescribedThreePowerAlgebra.cutMap_range_isClopen
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.PrescribedThreePowerAlgebra.coefficientSpec_finiteEtale
