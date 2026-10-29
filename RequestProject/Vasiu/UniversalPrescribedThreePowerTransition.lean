import RequestProject.Vasiu.UniversalPrescribedTransitionCompatibility
import RequestProject.Vasiu.SpecOverNativeAlgebraMap

/-! Actual adjacent transitions of the prescribed full-level algebras.
They are the UNIQUE lifts of the genuine unrefined transition through the
closed cut, with native coefficient scalars and literal section readbacks.
No finiteness/flatness/surjectivity of transition fibres is inferred here. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree
variable (R : Type) [CommRing R]

def prescribedThreePowerTransitionMap (r : ℕ) :
    Spec (CommRingCat.of (prescribedThreePowerAlgebra R (r+1)).carrier) ⟶
      Spec (CommRingCat.of (prescribedThreePowerAlgebra R r).carrier) :=
  Classical.choose (((prescribedThreePowerAlgebra R r).lifting_iff _
    (prescribedNextParameterMap R r)).mp (prescribedNextParameterMap_lower R r))

theorem prescribedThreePowerTransitionMap_cut (r : ℕ) :
    prescribedThreePowerTransitionMap R r ≫ (prescribedThreePowerAlgebra R r).cutMap =
      prescribedNextParameterMap R r :=
  (Classical.choose_spec (((prescribedThreePowerAlgebra R r).lifting_iff _
    (prescribedNextParameterMap R r)).mp (prescribedNextParameterMap_lower R r))).1

theorem prescribedThreePowerTransitionMap_unique (r : ℕ)
    (f : Spec (CommRingCat.of (prescribedThreePowerAlgebra R (r+1)).carrier) ⟶
      Spec (CommRingCat.of (prescribedThreePowerAlgebra R r).carrier))
    (hf : f ≫ (prescribedThreePowerAlgebra R r).cutMap = prescribedNextParameterMap R r) :
    f = prescribedThreePowerTransitionMap R r :=
  (Classical.choose_spec (((prescribedThreePowerAlgebra R r).lifting_iff _
    (prescribedNextParameterMap R r)).mp (prescribedNextParameterMap_lower R r))).2 f hf

theorem prescribedThreePowerTransitionMap_over (r : ℕ) :
    prescribedThreePowerTransitionMap R r ≫ (prescribedThreePowerAlgebra R r).baseMap =
      (prescribedThreePowerAlgebra R (r+1)).baseMap := by
  change prescribedThreePowerTransitionMap R r ≫
      ((prescribedThreePowerAlgebra R r).cutMap ≫ _) = _
  rw [← Category.assoc,prescribedThreePowerTransitionMap_cut,prescribedNextParameterMap_over]

theorem prescribedThreePowerTransitionMap_first (r : ℕ) :
    prescribedThreePowerTransitionMap R r ≫ (prescribedThreePowerAlgebra R r).first.val =
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        (prescribedThreePowerAlgebra R (r+1)).baseMap 3
        (prescribedThreePowerAlgebra R (r+1)).first).val := by
  change prescribedThreePowerTransitionMap R r ≫
      ((prescribedThreePowerAlgebra R r).cutMap ≫ (threePowerBasisAlgebra R r).first.val) = _
  rw [← Category.assoc,prescribedThreePowerTransitionMap_cut,prescribedNextParameterMap_first]

theorem prescribedThreePowerTransitionMap_second (r : ℕ) :
    prescribedThreePowerTransitionMap R r ≫ (prescribedThreePowerAlgebra R r).second.val =
      ((universalAbelianScheme R).toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul
        (prescribedThreePowerAlgebra R (r+1)).baseMap 3
        (prescribedThreePowerAlgebra R (r+1)).second).val := by
  change prescribedThreePowerTransitionMap R r ≫
      ((prescribedThreePowerAlgebra R r).cutMap ≫ (threePowerBasisAlgebra R r).second.val) = _
  rw [← Category.assoc,prescribedThreePowerTransitionMap_cut,prescribedNextParameterMap_second]

def prescribedThreePowerTransition (r : ℕ) :
    (prescribedThreePowerAlgebra R r).carrier →ₐ[CoordinateRing R]
      (prescribedThreePowerAlgebra R (r+1)).carrier :=
  specOverNativeAlgHom (prescribedThreePowerTransitionMap R r) (by
    rw [← (prescribedThreePowerAlgebra R r).baseMap_eq_spec,
      ← (prescribedThreePowerAlgebra R (r+1)).baseMap_eq_spec]
    exact prescribedThreePowerTransitionMap_over R r)

theorem prescribedThreePowerTransition_spec (r : ℕ) :
    Spec.map (CommRingCat.ofHom (prescribedThreePowerTransition R r).toRingHom) =
      prescribedThreePowerTransitionMap R r :=
  specOverNativeAlgHom_spec _ _

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerTransitionMap_cut
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerTransitionMap_first
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerTransitionMap_second
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.prescribedThreePowerTransition_spec
