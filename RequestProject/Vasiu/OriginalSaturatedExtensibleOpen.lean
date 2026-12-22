import RequestProject.Reuse.SaturatedExtensibleObligations
import RequestProject.Vasiu.OriginalProjectionIntegral
import RequestProject.Vasiu.OriginalLevelThreeCoefficientSmooth

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

/-! Saturation of any original extensible open at a literal original stage.
No QC or Noetherianity of the full scheme is assumed. These are exactly the
flatness/generic-fibre/stalk-dimension fields of IsExtensiblePair, stated
without importing the unrelated finite-level EP consumer closure. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree ICMGeometry
variable (R : Type) [CommRing R]

def originalStageArithmeticMap (i : ThreeDivisibleUnitDrinfeldLevel R) :
    Spec (.of (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier) ⟶ baseScheme R :=
  (originalPrescribedDrinfeldAlgebra R i.val i.property).baseMap ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R)))

def originalFullArithmeticMap : originalPrescribedDrinfeldLimitScheme R ⟶ baseScheme R :=
  originalPrescribedDrinfeldLimitBase R ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R)))

theorem originalProjection_arithmetic_over (i : ThreeDivisibleUnitDrinfeldLevel R) :
    originalPrescribedDrinfeldLimitProjection R i ≫ originalStageArithmeticMap R i =
      originalFullArithmeticMap R := by
  unfold originalStageArithmeticMap originalFullArithmeticMap
  rw [← Category.assoc, originalPrescribedDrinfeldLimitProjection_over]

theorem originalStageArithmeticMap_flat (h3 : IsUnit (3 : R))
    (i : ThreeDivisibleUnitDrinfeldLevel R) : Flat (originalStageArithmeticMap R i) := by
  let D := originalPrescribedDrinfeldAlgebra R i.val i.property
  letI : Etale D.baseMap := (D.baseMap_finiteEtale i.property).2
  letI : Algebra.Smooth R (CoordinateRing R) := originalCoordinateRing_smooth R h3
  letI : Flat D.baseMap := inferInstance
  letI : Flat (Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing R)))) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr
      (RingHom.flat_algebraMap_iff.mpr (Algebra.Smooth.flat (R := R) (A := CoordinateRing R)))
  change Flat (D.baseMap ≫ _)
  infer_instance

theorem originalLevelToLimitRing_integral (i : ThreeDivisibleUnitDrinfeldLevel R) :
    (originalPrescribedLevelToLimitRing R i).IsIntegral :=
  IsIntegralHom.SpecMap_iff.mp (originalPrescribedDrinfeldLimitProjection_integral R i)

def originalSaturatedStageOpen (i : ThreeDivisibleUnitDrinfeldLevel R)
    (U : (originalPrescribedDrinfeldLimitScheme R).Opens) :
    (Spec (.of (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier)).Opens :=
  integralSaturatedOpen (originalPrescribedLevelToLimitRing R i)
    (originalLevelToLimitRing_integral R i) U

/-- Exact complement-image formula; no changed or assumed smaller complement. -/
theorem originalSaturatedStageOpen_carrier (i : ThreeDivisibleUnitDrinfeldLevel R)
    (U : (originalPrescribedDrinfeldLimitScheme R).Opens) :
    (originalSaturatedStageOpen R i U : Set _) =
      ((originalPrescribedDrinfeldLimitProjection R i).base '' (U : Set _)ᶜ)ᶜ := rfl

theorem originalSaturatedStageOpen_extensible_obligations (h3 : IsUnit (3 : R))
    (i : ThreeDivisibleUnitDrinfeldLevel R)
    (U : (originalPrescribedDrinfeldLimitScheme R).Opens)
    (hgen : Set.range (genericFibreProj (originalFullArithmeticMap R)).base ⊆ U)
    (hcodim : ∀ x : originalPrescribedDrinfeldLimitScheme R, x ∉ U →
      (2 : WithBot ℕ∞) ≤ ringKrullDim ((originalPrescribedDrinfeldLimitScheme R).presheaf.stalk x)) :
    Flat (originalStageArithmeticMap R i) ∧
    Set.range (genericFibreProj (originalStageArithmeticMap R i)).base ⊆
      originalSaturatedStageOpen R i U ∧
    (∀ y : Spec (.of (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier),
      y ∉ originalSaturatedStageOpen R i U →
      (2 : WithBot ℕ∞) ≤ ringKrullDim
        ((Spec (.of (originalPrescribedDrinfeldAlgebra R i.val i.property).carrier)).presheaf.stalk y)) ∧
    (originalPrescribedDrinfeldLimitProjection R i) ⁻¹ᵁ originalSaturatedStageOpen R i U ≤ U := by
  refine ⟨originalStageArithmeticMap_flat R h3 i, ?_, ?_, ?_⟩
  · apply integralSaturatedOpen_genericFibre
    change Set.range (genericFibreProj
      (originalPrescribedDrinfeldLimitProjection R i ≫ originalStageArithmeticMap R i)).base ⊆ U
    rwa [originalProjection_arithmetic_over]
  · exact integralSaturatedOpen_codim_two _ _ U hcodim
  · exact integralSaturatedOpen_preimage_subset _ _ U
end VasiuICM.StandardModularUniversalProjectiveCurve
#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.originalSaturatedStageOpen_extensible_obligations
