import RequestProject.Vasiu.CanonicalShimuraModelComplexPoints
import RequestProject.Vasiu.ModularCurveHeckeCorrespondence
import RequestProject.Vasiu.StandardModularGL2PrincipalLevel

/-!
# Hecke-compatible families of rational modular models

This module packages the algebraic part of the level-indexed canonical-model
interface.  A Hecke map is an actual morphism over `Spec ℚ`, and its complex
points must realize the represented right translation between the exact
adelic double quotients.  Consequently its compatibility with the Galois
actions induced by complex uniformization is a theorem, not extra data.
-/

namespace VasiuICM
namespace CanonicalShimuraModel

open CategoryTheory AlgebraicGeometry
open ModularCurveShimura

/-- The actual modular principal level attached to an index `N ≥ 3` prime to
the fixed residue characteristic `p`. -/
noncomputable def modularPrincipalLevel {p : ℕ}
    (c : ModularPrincipalLevelIndex p) :
    Subgroup FiniteAdelicGL2 :=
  generalLinearTwoFiniteAdelePrincipalLevel c.1

theorem modularPrincipalLevel_le_integral {p : ℕ}
    (c : ModularPrincipalLevelIndex p) :
    modularPrincipalLevel c ≤ generalLinearTwoFiniteAdeleIntegralLevel :=
  generalLinearTwoFiniteAdelePrincipalLevel_le_integral c.1

/-- A morphism of rational schemes maps complex points over `Spec ℚ`. -/
noncomputable def rationalComplexPointsMap {X Y : RationalScheme}
    (f : X ⟶ Y) : RationalComplexPoints X → RationalComplexPoints Y :=
  fun x ↦ ⟨complexPointsMap f.left x.1, by
    change (x.1 ≫ f.left) ≫ Y.hom = complexToRationalBase
    rw [Category.assoc]
    -- Mathlib v4.31: `Over.w` is stated without the identity functor.
    rw [Over.w f]
    simpa using! x.2⟩

/-- A level-indexed family of rational modular models whose algebraic Hecke
maps realize the exact right translations on adelic double quotients. -/
structure HeckeCompatibleModelTower where
  model : (K : Subgroup FiniteAdelicGL2) → RationalScheme
  uniformization : (K : Subgroup FiniteAdelicGL2) →
    ComplexUniformization K (model K)
  heckeMap : (K : Subgroup FiniteAdelicGL2) → (r : FiniteAdelicGL2) →
    model K ⟶ model (rightConjugateLevel K r)
  equiv_hecke : ∀ (K : Subgroup FiniteAdelicGL2) (r : FiniteAdelicGL2)
      (z : ComplexShimuraPoints K),
    (uniformization (rightConjugateLevel K r)).equiv
        (rightTranslateLevel K r z) =
      rationalComplexPointsMap (heckeMap K r) ((uniformization K).equiv z)

/-- Algebraic Hecke compatibility forces fixed-level right translation to
commute with the Galois actions induced by the two rational models. -/
theorem HeckeCompatibleModelTower.rightTranslateLevel_galois
    (M : HeckeCompatibleModelTower)
    (K : Subgroup FiniteAdelicGL2) (r : FiniteAdelicGL2)
    (sigma : ComplexGalois) (z : ComplexShimuraPoints K) :
    rightTranslateLevel K r ((M.uniformization K).galoisAction.smul sigma z) =
      (M.uniformization (rightConjugateLevel K r)).galoisAction.smul sigma
        (rightTranslateLevel K r z) := by
  apply (M.uniformization (rightConjugateLevel K r)).equiv.injective
  calc
    (M.uniformization (rightConjugateLevel K r)).equiv
          (rightTranslateLevel K r
            ((M.uniformization K).galoisAction.smul sigma z)) =
        rationalComplexPointsMap (M.heckeMap K r)
          ((M.uniformization K).equiv
            ((M.uniformization K).galoisAction.smul sigma z)) :=
      M.equiv_hecke K r _
    _ = rationalComplexPointsMap (M.heckeMap K r)
          (sigma • (M.uniformization K).equiv z) := by
      rw [ComplexUniformization.equiv_galoisAction]
    _ = sigma • rationalComplexPointsMap (M.heckeMap K r)
          ((M.uniformization K).equiv z) := by
      apply Subtype.ext
      exact complexPointsMap_equivariant (M.heckeMap K r).left sigma
        ((M.uniformization K).equiv z).1
    _ = sigma • (M.uniformization (rightConjugateLevel K r)).equiv
          (rightTranslateLevel K r z) := by rw [M.equiv_hecke]
    _ = (M.uniformization (rightConjugateLevel K r)).equiv
          ((M.uniformization (rightConjugateLevel K r)).galoisAction.smul sigma
            (rightTranslateLevel K r z)) :=
      (ComplexUniformization.equiv_galoisAction
        (M.uniformization (rightConjugateLevel K r)) sigma _).symm

end CanonicalShimuraModel
end VasiuICM
