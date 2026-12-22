import RequestProject.Vasiu.OriginalSaturatedFullPatchRange
import Mathlib.AlgebraicGeometry.OpenImmersion

-- Mathlib v4.31: instance search on these stage tensor products is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: elaborating these stage tensor products is slower.
set_option maxHeartbeats 1000000

set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable {R : Type} [CommRing R] {i : ThreeDivisibleUnitDrinfeldLevel R}
  {O : (originalPrescribedDrinfeldLimitScheme R).Opens}
namespace OriginalSaturatedPrincipalCover
variable (C : OriginalSaturatedPrincipalCover R i O)

/-- Canonical factorization through the SAME original open. -/
def originalPatchMap (a : C.Index) :
    Spec (.of (actualLocalizedFullRing R i (C.element a))) ⟶ O :=
  IsOpenImmersion.lift O.ι (C.fullPatchMap a)
    (by rw [Scheme.Opens.range_ι]; exact C.fullPatch_range_subset a)

theorem originalPatchMap_fac (a : C.Index) :
    C.originalPatchMap a ≫ O.ι = C.fullPatchMap a :=
  IsOpenImmersion.lift_fac _ _ _

def originalPairMap (a b : C.Index) :
    Spec (.of (actualLocalizedFullRing R i (C.element a * C.element b))) ⟶ O :=
  Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (C.element a) (C.element b))) ≫
    C.originalPatchMap a

theorem originalPair_left (a b : C.Index) :
    Spec.map (CommRingCat.ofHom (actualLocalizedFullProductLeft R i (C.element a) (C.element b))) ≫
      C.originalPatchMap a = C.originalPairMap a b := rfl

end OriginalSaturatedPrincipalCover
end VasiuICM.StandardModularUniversalProjectiveCurve
