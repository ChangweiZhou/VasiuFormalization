import RequestProject.Vasiu.OriginalSaturatedPrincipalCover
import RequestProject.Vasiu.ActualLocalizedTailComparison

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R] (i : ThreeDivisibleUnitDrinfeldLevel R)
  (U : (originalPrescribedDrinfeldLimitScheme R).Opens)
local instance ActualControlledStageOpen_tailAlgebra (j : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R j.right) := actualStageTailAlgebra R i j

/-- The actual original transition, not a separately chosen base map. -/
def actualControlledStageMap (j : Under i) :
    Spec (.of (actualStageRing R j.right)) ⟶ Spec (.of (actualStageRing R i)) :=
  Spec.map ((originalPrescribedDrinfeldRingDiagram R).map j.hom)

/-- The controlled base is the pullback of the actual saturated open at i. -/
def actualControlledStageOpen (j : Under i) : (Spec (.of (actualStageRing R j.right))).Opens :=
  actualControlledStageMap R i j ⁻¹ᵁ originalSaturatedStageOpen R i U

namespace OriginalSaturatedPrincipalCover
variable {R i U} (C : OriginalSaturatedPrincipalCover R i U)

theorem controlled_mem_iff (j : Under i) (x : PrimeSpectrum (actualStageRing R j.right)) :
    x ∈ actualControlledStageOpen R i U j ↔
      ∃ a : C.Index, x ∈ PrimeSpectrum.basicOpen
        (algebraMap (actualStageRing R i) (actualStageRing R j.right) (C.element a)) := by
  change PrimeSpectrum.comap
    (algebraMap (actualStageRing R i) (actualStageRing R j.right)) x ∈
      originalSaturatedStageOpen R i U ↔ _
  rw [C.covers]
  constructor
  · rintro ⟨f,hf,hx⟩
    exact ⟨⟨f,hf⟩,hx⟩
  · rintro ⟨a,hx⟩
    exact ⟨a.val,a.property,hx⟩
end OriginalSaturatedPrincipalCover
end VasiuICM.StandardModularUniversalProjectiveCurve
