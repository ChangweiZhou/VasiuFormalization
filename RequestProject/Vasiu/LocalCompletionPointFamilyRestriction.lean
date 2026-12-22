import RequestProject.Vasiu.LocalCompletionPointPowerZero

/-! Actual localization of the completed base-change family, and its literal
original zeroth-thickening restriction triangle. -/
noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM
variable (B : Type u) [CommRing B] [IsLocalRing B]
variable {X : Scheme.{u}} (p : X ⟶ Spec (.of B))

abbrev localCompletionPointFamily :=
  pullback p (localCompletionPointSpecMap B ≫
    coefficientCompletedBaseStructure (IsLocalRing.maximalIdeal B))

def localCompletionPointFamilyToCompleted :
    localCompletionPointFamily B p ⟶
      coefficientCompletedFamily (IsLocalRing.maximalIdeal B) p :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ localCompletionPointSpecMap B)
    (by rw [Category.assoc, pullback.condition])

@[reassoc] theorem localCompletionPointFamilyToCompleted_fst :
    localCompletionPointFamilyToCompleted B p ≫ pullback.fst _ _ =
      pullback.fst p (localCompletionPointSpecMap B ≫
        coefficientCompletedBaseStructure (IsLocalRing.maximalIdeal B)) :=
  pullback.lift_fst ..

@[reassoc] theorem localCompletionPointFamilyToCompleted_snd :
    localCompletionPointFamilyToCompleted B p ≫ pullback.snd _ _ =
      pullback.snd p (localCompletionPointSpecMap B ≫
        coefficientCompletedBaseStructure (IsLocalRing.maximalIdeal B)) ≫
          localCompletionPointSpecMap B := pullback.lift_snd ..

def localCompletionPointFamilyPowerZeroRestriction :
    idealPowerFamily (IsLocalRing.maximalIdeal B) p 0 ⟶ localCompletionPointFamily B p :=
  pullback.lift (pullback.fst _ _)
    (pullback.snd _ _ ≫ localCompletionPointPowerZeroSpecMap B) (by
      rw [Category.assoc, ← Category.assoc (localCompletionPointPowerZeroSpecMap B),
        localCompletionPointPowerZeroSpecMap_completion,
        coefficientCompletedPowerBaseRestriction_structure, pullback.condition])

@[reassoc] theorem localCompletionPointFamilyPowerZeroRestriction_fst :
    localCompletionPointFamilyPowerZeroRestriction B p ≫ pullback.fst _ _ =
      pullback.fst p (idealPowerCoefficientStructure (IsLocalRing.maximalIdeal B) 0) :=
  pullback.lift_fst ..

@[reassoc] theorem localCompletionPointFamilyPowerZeroRestriction_snd :
    localCompletionPointFamilyPowerZeroRestriction B p ≫ pullback.snd _ _ =
      pullback.snd p (idealPowerCoefficientStructure (IsLocalRing.maximalIdeal B) 0) ≫
        localCompletionPointPowerZeroSpecMap B := pullback.lift_snd ..

@[reassoc] theorem localCompletionPointFamilyPowerZeroRestriction_completion :
    localCompletionPointFamilyPowerZeroRestriction B p ≫
      localCompletionPointFamilyToCompleted B p =
        coefficientCompletedFamilyPowerRestriction (IsLocalRing.maximalIdeal B) p 0 := by
  apply pullback.hom_ext
  · simp only [Category.assoc, localCompletionPointFamilyToCompleted_fst,
      localCompletionPointFamilyPowerZeroRestriction_fst,
      coefficientCompletedFamilyPowerRestriction_fst]
  · simp only [Category.assoc, localCompletionPointFamilyToCompleted_snd,
      localCompletionPointFamilyPowerZeroRestriction_snd_assoc,
      localCompletionPointPowerZeroSpecMap_completion,
      coefficientCompletedFamilyPowerRestriction_snd]

theorem localCompletionPointFamilyPowerZeroRestriction_section
    (s : Γ(coefficientCompletedFamily (IsLocalRing.maximalIdeal B) p,⊤)) :
    (localCompletionPointFamilyPowerZeroRestriction B p).appTop.hom
      ((localCompletionPointFamilyToCompleted B p).appTop.hom s) =
    (coefficientCompletedFamilyPowerRestriction (IsLocalRing.maximalIdeal B) p 0).appTop.hom s := by
  have h := congrArg (fun f => f.appTop)
    (localCompletionPointFamilyPowerZeroRestriction_completion B p)
  try dsimp only at h
  rw [Scheme.Hom.comp_appTop] at h
  exact ConcreteCategory.congr_hom h s

end VasiuICM
#print axioms VasiuICM.localCompletionPointFamilyPowerZeroRestriction_completion
#print axioms VasiuICM.localCompletionPointFamilyPowerZeroRestriction_section
