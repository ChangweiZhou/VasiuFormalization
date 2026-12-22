import RequestProject.Vasiu.OriginalClassifierPointMatrixCoefficient

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Higher section combinations through a re-marked classifier point, on
its actual pointed pullback comparison. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree AbelianSchemeCore OriginalMarkedFamily
variable (R : Type) [CommRing R] {i : UnitDrinfeldLevel R}
  (D : OriginalPrescribedDrinfeldAlgebra R i)
local instance classifierPointMatrixCombinationsGround : Algebra R D.carrier := outgoingSourceGroundAlgebra R D
variable {T : Type} [CommRing T] [Algebra R T]
variable (M : OriginalMarkedFamily T) (φ : D.carrier →ₐ[R] T)
variable (hc : Spec.map (CommRingCat.ofHom (classifierAlgHom R M).toRingHom) =
  Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ originalStageCoefficientMap R D)
  (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3))
  (U V : SchemeHomOver (𝟙 (Spec (.of T))) M.family.hom)
  (P Q : SchemeHomOver D.baseMap (universalAbelianScheme R).hom)
  (hU : (classifierProjectedSection R M U).val = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ P.val)
  (hV : (classifierProjectedSection R M V).val = Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Q.val)
include hc hU hV in
theorem classifierPoint_matrix_projectedLinComb (a b : ℕ) :
    (classifierProjectedSection R (M.matrix A)
      (M.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) U V a b)).val =
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
      (classifierProjectedSection R ((originalStageMarkedFamily R D).matrix A)
        ((originalStageMarkedFamily R D).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.linCombOver
          (𝟙 _) (originalStageIntrinsicSection R D P) (originalStageIntrinsicSection R D Q) a b)).val := by
  let e := classifierPointStagePullbackIso R D M φ hc
  have he0 := classifierPointStagePullbackIso_marked R D M φ hc
  have he := markedComparison_matrixBaseChange (originalStageMarkedFamily R D) M φ.toRingHom e he0 A
  have hu := classifierPointStagePullbackIso_section R D M φ hc U P hU
  have hv := classifierPointStagePullbackIso_section R D M φ hc V Q hV
  have hs := M.family.pointedMorphism_linComb
    ((originalStageMarkedFamily R D).baseChange φ.toRingHom).family.toCommGroupSchemeOver
    e.hom he0.1 he0.2.1 U V _ _ hu hv a b
  have hs' :
      (M.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.linCombOver (𝟙 _) U V a b).val ≫ e.hom =
      ((originalStageMarkedFamily R D).family.localMarkedLiftSection
        (Spec.map (CommRingCat.ofHom φ.toRingHom))
        ((originalStageMarkedFamily R D).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.linCombOver
          (𝟙 _) (originalStageIntrinsicSection R D P) (originalStageIntrinsicSection R D Q) a b)).val := by
    rw [(originalStageMarkedFamily R D).family.localMarkedLiftSection_linComb]
    exact hs
  calc
    _ = (classifierProjectedSection R (((originalStageMarkedFamily R D).matrix A).baseChange φ.toRingHom)
        ((originalStageMarkedFamily R D).family.localMarkedLiftSection
          (Spec.map (CommRingCat.ofHom φ.toRingHom))
          ((originalStageMarkedFamily R D).family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.linCombOver
            (𝟙 _) (originalStageIntrinsicSection R D P) (originalStageIntrinsicSection R D Q) a b))).val :=
      classifierProjectedSection_markedIso R _ _ _ he _ _ hs'
    _ = _ := classifierProjectedSection_baseChange R ((originalStageMarkedFamily R D).matrix A) φ _

end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.classifierPoint_matrix_projectedLinComb
