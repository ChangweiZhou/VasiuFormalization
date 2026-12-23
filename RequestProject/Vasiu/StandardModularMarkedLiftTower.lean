import RequestProject.Vasiu.UniformTrisectionMarkedLiftCoordinates
import RequestProject.Vasiu.StandardModularIntegralTower

/-! # The existing integral level-nine recursion as actual marked lift schemes

The recursive base is LevelNine R. Every later stage is the recursively
constructed product of the two whole tripling fibres. This is a scheme-level
interpretation of that recursion, without identifying the morphism intrinsically
as multiplication by three or identifying the schemes with adelic principal levels.
The structure-map comparison also descends along the actual coefficient maps to
the original level-three coordinate scheme and to the arithmetic base Spec R.
-/
noncomputable section
namespace VasiuICM.StandardModularLevelNine
open AlgebraicGeometry CategoryTheory Limits UniformTrisection
variable (R : Type) [CommRing R]

def towerMarkedLiftStage (n : ℕ) : Scheme := (levelNineTower R).markedLiftStage n

def towerMarkedLiftToBase (n : ℕ) :
    towerMarkedLiftStage R n ⟶ Spec (CommRingCat.of (LevelNine R)) :=
  (levelNineTower R).markedLiftToBase n

/-- The original tower ring represents the recursive whole-fibre lift problem. -/
def towerMarkedLiftIso (n : ℕ) :
    Over.mk (Spec.map (CommRingCat.ofHom ((levelNineTower R).iterateBaseMap n))) ≅
      Over.mk (towerMarkedLiftToBase R n) :=
  (levelNineTower R).iterateMarkedLiftIso n

/-- The source of the canonical comparison is the existing tower, definitionally. -/
def towerMarkedLiftSchemeIso (n : ℕ) :
    Spec (CommRingCat.of (tower R n).S) ≅ towerMarkedLiftStage R n :=
  (levelNineTower R).iterateMarkedLiftSchemeIso n

@[reassoc] theorem towerMarkedLiftSchemeIso_transition (n : ℕ) :
    (towerMarkedLiftSchemeIso R (n + 1)).hom ≫
        (levelNineTower R).markedLiftTransition n =
      Spec.map (CommRingCat.ofHom (algebraMap (tower R n).S (tower R n).T2)) ≫
        (towerMarkedLiftSchemeIso R n).hom :=
  (levelNineTower R).iterateMarkedLiftSchemeIso_transition n

@[reassoc] theorem towerMarkedLiftSchemeIso_over (n : ℕ) :
    (towerMarkedLiftSchemeIso R n).hom ≫ towerMarkedLiftToBase R n =
      Spec.map (CommRingCat.ofHom ((levelNineTower R).iterateBaseMap n)) :=
  (levelNineTower R).iterateMarkedLiftSchemeIso_over n

/-- Compatibility over the original level-three moduli base, using its actual
coefficient map into the level-nine algebra. -/
@[reassoc] theorem towerMarkedLiftSchemeIso_over_moduliBase (n : ℕ) :
    (towerMarkedLiftSchemeIso R n).hom ≫ towerMarkedLiftToBase R n ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap (StandardModularIntegralLevelThree.CoordinateRing R) (LevelNine R))) =
      Spec.map (CommRingCat.ofHom (((levelNineTower R).iterateBaseMap n).comp
        (algebraMap (StandardModularIntegralLevelThree.CoordinateRing R) (LevelNine R)))) := by
  rw [← Category.assoc, towerMarkedLiftSchemeIso_over, ← Spec.map_comp]
  rfl

/-- The same comparison is over the original arithmetic base, with both
coefficient maps retained explicitly. -/
@[reassoc] theorem towerMarkedLiftSchemeIso_over_arithmeticBase (n : ℕ) :
    (towerMarkedLiftSchemeIso R n).hom ≫ towerMarkedLiftToBase R n ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap (StandardModularIntegralLevelThree.CoordinateRing R) (LevelNine R))) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap R (StandardModularIntegralLevelThree.CoordinateRing R))) =
      Spec.map (CommRingCat.ofHom ((((levelNineTower R).iterateBaseMap n).comp
        (algebraMap (StandardModularIntegralLevelThree.CoordinateRing R) (LevelNine R))).comp
        (algebraMap R (StandardModularIntegralLevelThree.CoordinateRing R)))) := by
  have h := congrArg (fun f => f ≫ Spec.map (CommRingCat.ofHom
    (algebraMap R (StandardModularIntegralLevelThree.CoordinateRing R))))
    (towerMarkedLiftSchemeIso_over_moduliBase R n)
  try dsimp only at h
  rw [← Spec.map_comp] at h
  simpa only [Category.assoc] using! h

@[reassoc] theorem towerMarkedLiftSchemeIso_P (n : ℕ) :
    (towerMarkedLiftSchemeIso R n).hom ≫ (levelNineTower R).markedLiftPSection n =
      (tower R n).markedPSection :=
  (levelNineTower R).iterateMarkedLiftSchemeIso_P n

@[reassoc] theorem towerMarkedLiftSchemeIso_Q (n : ℕ) :
    (towerMarkedLiftSchemeIso R n).hom ≫ (levelNineTower R).markedLiftQSection n =
      (tower R n).markedQSection :=
  (levelNineTower R).iterateMarkedLiftSchemeIso_Q n

/-- The four next-coordinate identities specialize with the original maps. -/
theorem tower_next_coordinates (n : ℕ) :
    (tower R (n + 1)).markedPx =
      algebraMap (tower R n).T (tower R n).T2 (tower R n).liftPx ∧
    (tower R (n + 1)).markedPy =
      algebraMap (tower R n).T (tower R n).T2 (tower R n).liftPy ∧
    (tower R (n + 1)).markedQx = (tower R n).qFibreToT2
      (WeierstrassCubic.Tripling.fibreRoot (tower R n).a1 (tower R n).a3 (tower R n).markedQx) ∧
    (tower R (n + 1)).markedQy = (tower R n).qFibreToT2 (tower R n).qLevel.fibreYCoordinate :=
  ⟨(levelNineTower R).iterate_next_markedPx n, (levelNineTower R).iterate_next_markedPy n,
    (levelNineTower R).iterate_next_markedQx n, (levelNineTower R).iterate_next_markedQy n⟩

end VasiuICM.StandardModularLevelNine
#print axioms VasiuICM.StandardModularLevelNine.towerMarkedLiftStage
#print axioms VasiuICM.StandardModularLevelNine.towerMarkedLiftIso
#print axioms VasiuICM.StandardModularLevelNine.towerMarkedLiftSchemeIso
#print axioms VasiuICM.StandardModularLevelNine.towerMarkedLiftSchemeIso_transition
#print axioms VasiuICM.StandardModularLevelNine.towerMarkedLiftSchemeIso_over
#print axioms VasiuICM.StandardModularLevelNine.towerMarkedLiftSchemeIso_over_moduliBase
#print axioms VasiuICM.StandardModularLevelNine.towerMarkedLiftSchemeIso_over_arithmeticBase
#print axioms VasiuICM.StandardModularLevelNine.towerMarkedLiftSchemeIso_P
#print axioms VasiuICM.StandardModularLevelNine.towerMarkedLiftSchemeIso_Q
#print axioms VasiuICM.StandardModularLevelNine.tower_next_coordinates
#print axioms VasiuICM.StandardModularLevelNine.towerMarkedLiftToBase
