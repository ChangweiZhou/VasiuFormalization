import RequestProject.Vasiu.StandardModularIntegralLevelNine
import RequestProject.Vasiu.StandardModularIntegralLevelThreeProduction

/-!
# `Y(9)` as a scheme over the integral level-three model

Iteration 3 (`docs/ITERATION_03_LOG.md`), packaging item of the external review of `d5973ca`.

`StandardModularIntegralLevelNine` constructs the level-nine algebra `LevelNine O` over the
integral level-three coordinate ring `CoordinateRing O`.  Here:

* `levelNineScheme O := Spec (LevelNine O)` and `toLevelThree O : levelNineScheme O ⟶
  StandardModularIntegralLevelThreeModel.scheme O` — the same carrier as the repository's
  integral level-three model (`modularIntegralLevelThreeModel` at the modular base);
* `toLevelThree` is **étale**, **finite** and **surjective** (`toLevelThree_etale`,
  `toLevelThree_isFinite`, `toLevelThree_surjective`);
* `levelNineModel`: the composite structure morphism to `Spec O`, and at the modular
  arithmetic base the morphism lands in `modularIntegralLevelThreeModel`'s carrier
  (`toModularLevelThree`).
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace VasiuICM
namespace StandardModularLevelNine

open StandardModularIntegralLevelThree

variable (O : Type) [CommRing O]

/-- **The integral level-nine scheme** `Spec (LevelNine O)`. -/
def levelNineScheme : Scheme.{0} := Spec (CommRingCat.of (LevelNine O))

/-- **The forgetful morphism `Y(9) → Y(3)`**, `(P, Q) ↦ (3P, 3Q) = (T, Q₀)`. -/
def toLevelThree : levelNineScheme O ⟶ StandardModularIntegralLevelThreeModel.scheme O :=
  Spec.map (CommRingCat.ofHom (algebraMap (CoordinateRing O) (LevelNine O)))

instance toLevelThree_etale : Etale (toLevelThree O) := by
  rw [toLevelThree, HasRingHomProperty.Spec_iff (P := @Etale), CommRingCat.hom_ofHom,
    RingHom.etale_algebraMap]
  exact levelNine_etale O

instance toLevelThree_isFinite : IsFinite (toLevelThree O) := by
  rw [toLevelThree, IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
  exact levelNine_finite O

instance toLevelThree_surjective : Surjective (toLevelThree O) :=
  ⟨levelNine_comap_surjective O⟩

/-- The structure morphism of `Y(9)` to `Spec O`. -/
def levelNineStructureMorphism : levelNineScheme O ⟶ ICMGeometry.baseScheme O :=
  toLevelThree O ≫ StandardModularIntegralLevelThreeModel.structureMorphism O

end StandardModularLevelNine
end VasiuICM

#print axioms VasiuICM.StandardModularLevelNine.toLevelThree_etale
#print axioms VasiuICM.StandardModularLevelNine.toLevelThree_isFinite
#print axioms VasiuICM.StandardModularLevelNine.toLevelThree_surjective
