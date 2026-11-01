import RequestProject.Vasiu.ActualLocalizedTripleAmbientPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Mono
import Mathlib.AlgebraicGeometry.OpenImmersion

set_option autoImplicit false
noncomputable section
attribute [local instance 2000] Algebra.toSMul
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace VasiuICM.StandardModularUniversalProjectiveCurve
variable (R : Type) [CommRing R]
local instance ActualLocalizedTriplePullback_tailAlgebra (i : ThreeDivisibleUnitDrinfeldLevel R) (j : Under i) :
    Algebra (actualStageRing R i) (actualStageRing R j.right) := actualStageTailAlgebra R i j
variable (i : ThreeDivisibleUnitDrinfeldLevel R) (s t u : actualStageRing R i) (j : Under i)

private theorem tripleProductLeft_ground (v : actualStageRing R i) :
    Spec.map (CommRingCat.ofHom (actualLocalizedStageProductLeft R i s v j)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (actualStageRing R j.right)
        (actualLocalizedStageRing R i s j))) =
    Spec.map (CommRingCat.ofHom (algebraMap (actualStageRing R j.right)
      (actualLocalizedStageRing R i (s*v) j))) := by
  have h : (actualLocalizedStageProductLeft R i s v j).comp
      (algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i s j)) =
      algebraMap (actualStageRing R j.right) (actualLocalizedStageRing R i (s*v) j) := by
    apply RingHom.ext
    exact actualLocalizedStageProductLeft_numerator R i s v j
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

/-- The actual pair12/pair13 square over the actual first principal patch. -/
theorem actualLocalizedStageTriple_isPullback :
    IsPullback
      (Spec.map (CommRingCat.ofHom (actualLocalizedStagePair12ToTriple R i s t u j)))
      (Spec.map (CommRingCat.ofHom (actualLocalizedStagePair13ToTriple R i s t u j)))
      (Spec.map (CommRingCat.ofHom (actualLocalizedStageProductLeft R i s t j)))
      (Spec.map (CommRingCat.ofHom (actualLocalizedStageProductLeft R i s u j))) := by
  let h := Spec.map (CommRingCat.ofHom (algebraMap (actualStageRing R j.right)
    (actualLocalizedStageRing R i s j)))
  letI : IsOpenImmersion h :=
    IsOpenImmersion.of_isLocalization
      (algebraMap (actualStageRing R i) (actualStageRing R j.right) s)
  let H := actualLocalizedStageTriple_ambient_isPullback R i s t u j
  exact IsPullback.of_isLimit (PullbackCone.isLimitOfFactors _ _ h _ _
    (tripleProductLeft_ground R i s j t)
    (tripleProductLeft_ground R i s j u) H.cone H.isLimit)

end VasiuICM.StandardModularUniversalProjectiveCurve
