import RequestProject.Vasiu.StandardModularLevelThreeClassifyingMap

/-! The actual normalized marked equation has a literal cube discriminant.
This is an exact polynomial identity, including all cancellation cases. -/
noncomputable section
namespace VasiuICM
open WeierstrassCurve VasiuFLT.ModularCurve
open StandardModularLevelThreeNormalInverse StandardModularIntegralLevelThree
variable {K : Type*} [Field K]

theorem markedNormalParameters_discriminant_cube (p : Parameters K) :
    p.curve.Δ = (p.b * (3*p.d-3-2*p.a))^3 := by
  have hs : p.a^3-27*p.b = (3*p.d-3-2*p.a)^3 := by
    rw [p.b_formula]
    have hf := p.level_relation
    dsimp only [normalRelation] at hf
    linear_combination (9*p.a-9*p.d+9)*hf
  rw [p.curve_delta, hs, mul_pow]

theorem discriminant_cube_of_variableChange
    (W : WeierstrassCurve K) (C : VariableChange K) (z : K)
    (h : (C • W).Δ = z^3) : W.Δ = ((C.u : K)^4*z)^3 := by
  calc
    W.Δ = (C.u : K)^12 * (C • W).Δ := by
      rw [variableChange_Δ]
      simp only [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
    _ = ((C.u : K)^4*z)^3 := by rw [h]; ring

theorem coordinateLevelThree_discriminant_is_cube (W : WeierstrassCurve K)
    (hu : IsUnit ((3 : K)*W.Δ)) (D : LevelPData K)
    (hD : IsLevelPStructure W 3 D) : ∃ z : K, W.Δ=z^3 := by
  let p := classifyingParameters W hu D hD
  have hp := markedNormalParameters_discriminant_cube p
  dsimp only [p] at hp
  rw [classifyingParameters_curve] at hp
  change (normalizingChange W hu D hD • W).Δ = _ at hp
  exact ⟨_, discriminant_cube_of_variableChange W (normalizingChange W hu D hD) _ hp⟩

end VasiuICM
#print axioms VasiuICM.markedNormalParameters_discriminant_cube
#print axioms VasiuICM.discriminant_cube_of_variableChange
#print axioms VasiuICM.coordinateLevelThree_discriminant_is_cube
