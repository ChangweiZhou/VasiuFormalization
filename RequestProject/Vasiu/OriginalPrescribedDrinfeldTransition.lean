import RequestProject.Vasiu.OriginalPrescribedDrinfeldTransitionCompatibility
import RequestProject.Vasiu.SpecOverNativeAlgebraMap

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Actual divisibility transitions of the prescribed full-level algebras.
They are the UNIQUE lifts of the genuine unrefined transition through the
closed cut, with native coefficient scalars and literal section readbacks.
No finiteness/flatness/surjectivity of transition fibres is inferred here. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]
variable {i j : UnitDrinfeldLevel R} (hij : i ≤ j) (hthree : 3 ∣ i.val)
  (D : OriginalPrescribedDrinfeldAlgebra R i) (E : OriginalPrescribedDrinfeldAlgebra R j)

def originalPrescribedDrinfeldTransitionMap :
    Spec (CommRingCat.of E.carrier) ⟶
      Spec (CommRingCat.of D.carrier) :=
  Classical.choose ((D.lifting_iff _
    (originalPrescribedParameterMap R hij E)).mp (originalPrescribedParameterMap_lower R hij E hthree))

theorem originalPrescribedDrinfeldTransitionMap_cut :
    originalPrescribedDrinfeldTransitionMap R hij hthree D E ≫ D.cutMap =
      originalPrescribedParameterMap R hij E :=
  (Classical.choose_spec ((D.lifting_iff _
    (originalPrescribedParameterMap R hij E)).mp (originalPrescribedParameterMap_lower R hij E hthree))).1

theorem originalPrescribedDrinfeldTransitionMap_unique
    (f : Spec (CommRingCat.of E.carrier) ⟶
      Spec (CommRingCat.of D.carrier))
    (hf : f ≫ D.cutMap = originalPrescribedParameterMap R hij E) :
    f = originalPrescribedDrinfeldTransitionMap R hij hthree D E :=
  (Classical.choose_spec ((D.lifting_iff _
    (originalPrescribedParameterMap R hij E)).mp (originalPrescribedParameterMap_lower R hij E hthree))).2 f hf

theorem originalPrescribedDrinfeldTransitionMap_over :
    originalPrescribedDrinfeldTransitionMap R hij hthree D E ≫ D.baseMap =
      E.baseMap := by
  change originalPrescribedDrinfeldTransitionMap R hij hthree D E ≫
      (D.cutMap ≫ _) = _
  rw [← Category.assoc,originalPrescribedDrinfeldTransitionMap_cut,originalPrescribedParameterMap_over]

theorem originalPrescribedDrinfeldTransitionMap_first :
    originalPrescribedDrinfeldTransitionMap R hij hthree D E ≫ D.first.val =
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        E.baseMap (j.val/i.val)
        E.first).val := by
  change originalPrescribedDrinfeldTransitionMap R hij hthree D E ≫
      (D.cutMap ≫ (universalDrinfeldPackage R i).univ.1.1.val) = _
  rw [← Category.assoc,originalPrescribedDrinfeldTransitionMap_cut,originalPrescribedParameterMap_first]

theorem originalPrescribedDrinfeldTransitionMap_second :
    originalPrescribedDrinfeldTransitionMap R hij hthree D E ≫ D.second.val =
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        E.baseMap (j.val/i.val)
        E.second).val := by
  change originalPrescribedDrinfeldTransitionMap R hij hthree D E ≫
      (D.cutMap ≫ (universalDrinfeldPackage R i).univ.1.2.val) = _
  rw [← Category.assoc,originalPrescribedDrinfeldTransitionMap_cut,originalPrescribedParameterMap_second]

def originalPrescribedDrinfeldTransition :
    D.carrier →ₐ[CoordinateRing R]
      E.carrier :=
  specOverNativeAlgHom (originalPrescribedDrinfeldTransitionMap R hij hthree D E) (by
    rw [← D.baseMap_eq_spec,
      ← E.baseMap_eq_spec]
    exact originalPrescribedDrinfeldTransitionMap_over R hij hthree D E)

theorem originalPrescribedDrinfeldTransition_spec :
    Spec.map (CommRingCat.ofHom (originalPrescribedDrinfeldTransition R hij hthree D E).toRingHom) =
      originalPrescribedDrinfeldTransitionMap R hij hthree D E :=
  specOverNativeAlgHom_spec _ _

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldTransitionMap_cut
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldTransitionMap_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldTransitionMap_second
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalPrescribedDrinfeldTransition_spec
