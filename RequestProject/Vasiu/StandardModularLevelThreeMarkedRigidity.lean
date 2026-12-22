import RequestProject.Vasiu.StandardModularLevelThreeMarkedPresentationBaseChange

/-! # Rigidity and cocycles for genuine marked coordinate changes

Unique normalization makes the action on actual marked presentations free.
Thus a coordinate change between two such presentations is unique, and any
compatible pairwise changes automatically satisfies the cocycle identity.
These are coordinate statements; local presentations of arbitrary elliptic
families and their geometric realization remain separate obligations.
-/

noncomputable section

namespace VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation

open VasiuFLT.ModularCurve

variable {T : Type*} [CommRing T]

/-- The actual unique normalizer of a marked presentation. -/
def normalizer (P : MarkedPresentation T) : WeierstrassCurve.VariableChange T :=
  VasiuFLT.ModularCurve.normalizingChange P.curve P.unit_condition P.marking P.isLevel

theorem normalizer_variableChange_mul (P : MarkedPresentation T)
    (C : WeierstrassCurve.VariableChange T) :
    (P.variableChange C).normalizer * C = P.normalizer :=
  normalizingChange_variableChange_mul P.curve P.unit_condition P.marking P.isLevel C

/-- The full ordered level-three marking removes every coordinate stabilizer. -/
theorem variableChange_injective (P : MarkedPresentation T) :
    Function.Injective P.variableChange := by
  intro C D h
  have hC := normalizer_variableChange_mul P C
  have hD := normalizer_variableChange_mul P D
  rw [h] at hC
  exact mul_left_cancel (hC.trans hD.symm)

theorem variableChange_eq_self_iff (P : MarkedPresentation T)
    (C : WeierstrassCurve.VariableChange T) :
    P.variableChange C = P ↔ C = 1 := by
  constructor
  · intro h
    apply variableChange_injective P
    simpa only [variableChange_one] using! h
  · rintro rfl
    exact variableChange_one P

/-- Equivalence gives a unique actual change, rather than only a quotient class. -/
theorem existsUnique_variableChange {P Q : MarkedPresentation T}
    (h : IsEquivalent P Q) :
    ∃! C : WeierstrassCurve.VariableChange T, P.variableChange C = Q := by
  obtain ⟨C, hC⟩ := (isEquivalent_iff_exists_variableChange P Q).mp h
  exact ⟨C, hC, fun D hD => variableChange_injective P (hD.trans hC.symm)⟩

/-- Once the source and target presentations match, the transition cocycle is
forced by rigidity and need not be independently postulated. -/
theorem variableChange_cocycle {P Q S : MarkedPresentation T}
    (C D E : WeierstrassCurve.VariableChange T)
    (hC : P.variableChange C = Q) (hD : Q.variableChange D = S)
    (hE : P.variableChange E = S) : D * C = E := by
  apply variableChange_injective P
  rw [← variableChange_variableChange, hC, hD, hE]

/-- The unique change is explicitly the ratio of the two normalizers. -/
theorem variableChange_eq_normalizer_ratio {P Q : MarkedPresentation T}
    (C : WeierstrassCurve.VariableChange T) (hC : P.variableChange C = Q) :
    C = Q.normalizer⁻¹ * P.normalizer := by
  have h := normalizer_variableChange_mul P C
  rw [hC] at h
  calc
    C = Q.normalizer⁻¹ * (Q.normalizer * C) := by simp
    _ = Q.normalizer⁻¹ * P.normalizer := by rw [h]

end VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation

#print axioms VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation.existsUnique_variableChange
#print axioms VasiuICM.StandardModularIntegralLevelThree.MarkedPresentation.variableChange_cocycle
