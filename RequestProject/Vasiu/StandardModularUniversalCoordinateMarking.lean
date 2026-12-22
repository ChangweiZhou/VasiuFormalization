import RequestProject.Vasiu.StandardModularLevelThreeClassifyingMapBaseChange

/-! # The original universal curve has the actual coordinate level-three marking

The prescribed points `(0,0)` and `(C,B+C)` satisfy all six fields of the
coordinate predicate. Their unique normalizer is the explicitly constructed
scaling, and the classifying map of this family is the identity on its original
coefficient ring. Intrinsic group-scheme Drinfeld compatibility is separate.
-/

noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree
open VasiuFLT.ModularCurve StandardModularLevelThreeNormalInverse
variable (R : Type) [CommRing R]

/-- The original coefficient relation forces three to be a unit. -/
theorem coordinateThree_isUnit : IsUnit (3 : CoordinateRing R) := by
  have h := (cCoord_isUnit R).pow 2
  rw [cCoord_sq] at h
  have h3 := (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h)).neg
  simpa only [neg_neg] using! h3

def universalCoordinateMarking : LevelPData (CoordinateRing R) :=
  ⟨0, 0, cCoord R, bCoord R + cCoord R⟩

theorem universalCoordinateMarking_isLevel :
    IsLevelPStructure (universalCurve R) 3 (universalCoordinateMarking R) where
  equation_P := firstLevelPoint_onCurve R
  equation_Q := secondLevelPoint_onCurve R
  preΨ_P := by
    change ((universalCurve R).preΨ (3 : ℤ)).eval 0 = 0
    rw [WeierstrassCurve.preΨ_three]
    exact firstLevelPoint_psiThree R
  preΨ_Q := by
    change ((universalCurve R).preΨ (3 : ℤ)).eval (cCoord R) = 0
    rw [WeierstrassCurve.preΨ_three]
    exact secondLevelPoint_psiThree R
  isUnit_indepElt_PQ := by
    change IsUnit (indepElt (universalCurve R) 3 0 (cCoord R))
    rw [indepElt_three, sub_zero]
    exact cCoord_isUnit R
  isUnit_indepElt_QP := by
    change IsUnit (indepElt (universalCurve R) 3 (cCoord R) 0)
    rw [indepElt_three, zero_sub]
    exact (cCoord_isUnit R).neg

theorem universalCurve_three_mul_delta_isUnit :
    IsUnit ((3 : CoordinateRing R) * (universalCurve R).Δ) :=
  (coordinateThree_isUnit R).mul
    ((WeierstrassCurve.isElliptic_iff (universalCurve R)).mp (universalCurve_isElliptic R))

theorem universalCoordinateMarking_normalForm :
    IsNormalForm 3 (normalCurve R)
      ((universalCoordinateMarking R).variableChange (normalizingChange R)) := by
  rw [isNormalForm_three]
  refine ⟨normalCurve_a₂ R, normalCurve_a₄ R, normalCurve_a₆ R,
    (firstLevelPoint_normalCoordinates R).1, (firstLevelPoint_normalCoordinates R).2, ?_⟩
  exact (secondLevelPoint_normalCoordinates R).1.trans
    (secondLevelPoint_normalCoordinates R).2.symm

/-- The canonical normalizer of the original marking is the literal known scaling. -/
theorem universalCoordinateMarking_normalizer :
    VasiuFLT.ModularCurve.normalizingChange (universalCurve R)
      (universalCurve_three_mul_delta_isUnit R) (universalCoordinateMarking R)
      (universalCoordinateMarking_isLevel R) = normalizingChange R := by
  symm
  exact VasiuFLT.ModularCurve.normalizingChange_unique _ _ _ _ _
    (universalCoordinateMarking_normalForm R)

theorem universalCoordinateMarking_classifyingParameters :
    classifyingParameters (universalCurve R) (universalCurve_three_mul_delta_isUnit R)
      (universalCoordinateMarking R) (universalCoordinateMarking_isLevel R) =
      normalParameters R := by
  apply Parameters.ext
  · rw [classifyingParameters_a]
    unfold VasiuFLT.ModularCurve.normalizedCurve
    rw [universalCoordinateMarking_normalizer]
    rfl
  · rw [classifyingParameters_b]
    unfold VasiuFLT.ModularCurve.normalizedCurve
    rw [universalCoordinateMarking_normalizer]
    rfl
  · rw [classifyingParameters_d]
    unfold VasiuFLT.ModularCurve.normalizedData
    rw [universalCoordinateMarking_normalizer]
    exact (secondLevelPoint_normalCoordinates R).1

/-- The original family's actual classifying map is its identity. -/
theorem universalCoordinateMarking_classifyingMap :
    markedClassifyingMap R (universalCurve R) (universalCurve_three_mul_delta_isUnit R)
      (universalCoordinateMarking R) (universalCoordinateMarking_isLevel R) =
      AlgHom.id R (CoordinateRing R) := by
  unfold markedClassifyingMap
  rw [universalCoordinateMarking_classifyingParameters]
  have h : normalParameterOfAlgHom R (AlgHom.id R (CoordinateRing R)) =
      normalParameters R := by
    apply Parameters.ext <;> rfl
  rw [← h]
  exact normalParameterEval_ofAlgHom R _

end VasiuICM.StandardModularIntegralLevelThree

#print axioms VasiuICM.StandardModularIntegralLevelThree.universalCoordinateMarking_isLevel
#print axioms VasiuICM.StandardModularIntegralLevelThree.universalCoordinateMarking_classifyingMap
