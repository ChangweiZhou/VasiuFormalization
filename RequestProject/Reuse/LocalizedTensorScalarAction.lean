import RequestProject.Reuse.LocalizedTensorComparison
import RequestProject.Reuse.LocalizedScalarLinearity
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.FiniteStability

/-! The raw tensor ring acquires its genuine localized left scalar action.
Its underlying ring is unchanged. No C→L map is introduced. -/
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
namespace VasiuICM.LocalizedTensor
variable (D C L K B : Type*) [CommRing D] [CommRing C] [CommRing L]
  [CommRing K] [CommRing B]
  [Algebra D C] [Algebra D L] [Algebra D B] [Algebra C B] [IsScalarTower D C B]
  [Algebra L K] [Algebra D K] [IsScalarTower D L K]
  [Algebra C K] [IsScalarTower D C K]
  (s : D) [IsLocalization.Away s C]
  [IsLocalization.Away (algebraMap D L s) K]

def rawLocalizedAlgebra : Algebra K (L ⊗[D] B) :=
  (localizedLeft D C L K B s).toAlgebra

theorem rawLocalizedScalarTower :
    letI := rawLocalizedAlgebra D C L K B s
    IsScalarTower L K (L ⊗[D] B) := by
  letI := rawLocalizedAlgebra D C L K B s
  apply IsScalarTower.of_algebraMap_eq
  intro l
  exact (localizedLeft_numerator D C L K B s l).symm

theorem rawLocalized_finitePresentation [Algebra.FinitePresentation C B] :
    letI := rawLocalizedAlgebra D C L K B s
    Algebra.FinitePresentation K (L ⊗[D] B) := by
  letI := rawLocalizedAlgebra D C L K B s
  letI := rawLocalizedScalarTower D C L K B s
  letI : Algebra.FinitePresentation D B :=
    finitePresentation_of_localizedScalars D C B s
  letI : Algebra.FinitePresentation L K :=
    IsLocalization.Away.finitePresentation (algebraMap D L s)
  exact Algebra.FinitePresentation.of_restrict_scalars_finitePresentation
    L K (L ⊗[D] B)

end VasiuICM.LocalizedTensor
#print axioms VasiuICM.LocalizedTensor.rawLocalizedScalarTower
#print axioms VasiuICM.LocalizedTensor.rawLocalized_finitePresentation
