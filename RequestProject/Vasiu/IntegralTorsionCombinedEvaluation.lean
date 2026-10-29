import RequestProject.Vasiu.IntegralThreeTorsionData

/-! The integral eight-section CRT together with the separate origin.
The index here records geometric components only, not a group law. -/
noncomputable section
namespace VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionComponents
open IntegralTorsionSections
variable (R : Type) [CommRing R]
abbrev TorsionComponentIndex := Unit ⊕ (Fin 4 × Bool)

def combinedEvaluation :
    (CoordinateRing R × (universalTorsionData R).Alg) →+*
      (TorsionComponentIndex → CoordinateRing R) where
  toFun z := Sum.elim (fun _ => z.1) (fun i => (universalTorsionData R).evalPt i z.2)
  map_one' := by funext i; cases i <;> simp
  map_mul' x y := by funext i; cases i <;> simp
  map_zero' := by funext i; cases i <;> simp
  map_add' x y := by funext i; cases i <;> simp

@[simp] theorem combinedEvaluation_origin (z) :
    combinedEvaluation R z (Sum.inl ()) = z.1 := rfl
@[simp] theorem combinedEvaluation_affine (z) (i : Fin 4 × Bool) :
    combinedEvaluation R z (Sum.inr i) = (universalTorsionData R).evalPt i z.2 := rfl

theorem combinedEvaluation_injective : Function.Injective (combinedEvaluation R) := by
  intro x y h
  apply Prod.ext
  · exact congrFun h (Sum.inl ())
  · apply (universalTorsionData R).Phi_injective
    funext i
    exact congrFun h (Sum.inr i)

theorem combinedEvaluation_surjective : Function.Surjective (combinedEvaluation R) := by
  intro f
  obtain ⟨z,hz⟩ := (universalTorsionData R).Phi_surjective (fun i => f (Sum.inr i))
  refine ⟨(f (Sum.inl ()),z),?_⟩
  funext i
  cases i with
  | inl u => cases u; rfl
  | inr i => exact congrFun hz i

def combinedEvaluationEquiv :
    (CoordinateRing R × (universalTorsionData R).Alg) ≃+*
      (TorsionComponentIndex → CoordinateRing R) :=
  RingEquiv.ofBijective (combinedEvaluation R)
    ⟨combinedEvaluation_injective R,combinedEvaluation_surjective R⟩

end VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionComponents
#print axioms VasiuICM.StandardModularIntegralLevelThree.IntegralTorsionComponents.combinedEvaluationEquiv
