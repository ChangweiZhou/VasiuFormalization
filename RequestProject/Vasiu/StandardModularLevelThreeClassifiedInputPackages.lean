import RequestProject.Concrete.LevelModuliPackageTransport
import RequestProject.Vasiu.StandardModularLevelThreeClassifiedCompatibleFibre

/-! # Actual finite representing packages for the classified input equation

The coefficient tensor packages of the original family are transported through
the actual marked-change natural point equivalence. Their algebra is retained
literally, their universal basis is inverse transported, and uniqueness of
classifiers is inherited from the genuine representing property. No input
representing package or geometric comparison is assumed.
-/

set_option autoImplicit false
noncomputable section

namespace VasiuICM.StandardModularIntegralLevelThree

open AlgebraicGeometry CategoryTheory WeierstrassCubic
open StandardModularUniversalProjectiveCurve
open scoped TensorProduct

local instance classifiedInputPackage_separated {A : Type} [CommRing A]
    (W : WeierstrassCurve A) [W.IsElliptic] :
    IsSeparated (projectiveCommGroupScheme W).hom := by
  change IsSeparated (structureMorphism W)
  dsimp only [structureMorphism]
  infer_instance

variable (R : Type) [CommRing R]
variable {T : Type} [CommRing T] [Algebra R T]
variable (M : MarkedPresentation T)

/-- The computed marked change gives the actual point equivalence at every level. -/
def classifiedDrinfeldPointsEquiv (n : ℕ) (B : Type) [CommRing B] [Algebra T B] :
    (projectiveCommGroupScheme M.curve).DrinfeldPoints (R := T) n B ≃
      (projectiveCommGroupScheme
        (originalMarkedPullback R (originalMarkedClassifier R M)).curve).DrinfeldPoints
          (R := T) n B :=
  (originalMarkedPullback R (originalMarkedClassifier R M)).drinfeldPointsEquivOfChange
    M (originalClassifiedChange R M) (originalClassifiedChange_spec R M) n B

theorem classifiedDrinfeldPointsEquiv_map (n : ℕ)
    {B D : Type} [CommRing B] [Algebra T B] [CommRing D] [Algebra T D]
    (phi : B →ₐ[T] D)
    (x : (projectiveCommGroupScheme M.curve).DrinfeldPoints (R := T) n B) :
    classifiedDrinfeldPointsEquiv R M n D
        ((projectiveCommGroupScheme M.curve).drinfeldPointMap (R := T) n phi x) =
      (projectiveCommGroupScheme
        (originalMarkedPullback R (originalMarkedClassifier R M)).curve).drinfeldPointMap
          (R := T) n phi (classifiedDrinfeldPointsEquiv R M n B x) :=
  (originalMarkedPullback R (originalMarkedClassifier R M)).drinfeldPointsEquivOfChange_map
    M (originalClassifiedChange R M) (originalClassifiedChange_spec R M) n phi x

/-- The original tensor ring now represents the actual input equation's basis functor. -/
def classifiedInputLevelPackage (i : UnitDrinfeldLevel R) : ClassifiedLevelPackage R M i.val :=
  LevelModuli.NaturalEquivConstruction.transportPackage
    ((projectiveCommGroupScheme M.curve).drinfeldLevelModuliDatum (R := T) i.val
      (originalMarkedClassifier R M (universalJInvariant R)))
    ((projectiveCommGroupScheme
      (originalMarkedPullback R (originalMarkedClassifier R M)).curve).drinfeldLevelModuliDatum
        (R := T) i.val (originalMarkedClassifier R M (universalJInvariant R)))
    (fun B _ _ => classifiedDrinfeldPointsEquiv R M i.val B)
    (by
      intro B D instB algB instD algD phi x
      exact classifiedDrinfeldPointsEquiv_map R M i.val phi x)
    (originalClassifiedPullbackPackage R M i)

/-- Transport changes the universal basis, while retaining the original tensor algebra. -/
@[simp] theorem classifiedInputLevelPackage_ring (i : UnitDrinfeldLevel R) :
    (classifiedInputLevelPackage R M i).B₀ = (originalClassifiedPullbackPackage R M i).B₀ := rfl

/-- The representing ring is literally the coefficient tensor of the original finite ring. -/
theorem classifiedInputLevelPackage_tensorRing (i : UnitDrinfeldLevel R) :
    letI : Algebra (CoordinateRing R) T := (originalMarkedClassifier R M).toRingHom.toAlgebra
    (classifiedInputLevelPackage R M i).B₀ =
      T ⊗[CoordinateRing R] (universalDrinfeldPackage R i).B₀ := rfl

local instance : (universalCurve R).IsElliptic := universalCurve_isElliptic R

/-- The constructed input package is finite over the actual input coefficient ring. -/
instance classifiedInputLevelPackage_finite (i : UnitDrinfeldLevel R) :
    Module.Finite T (classifiedInputLevelPackage R M i).B₀ := by
  letI : Algebra (CoordinateRing R) T := (originalMarkedClassifier R M).toRingHom.toAlgebra
  exact coefficientDrinfeldTensorPackage_finite (B := T) (universalCurve R) i.val
    (universalJInvariant R) (universalDrinfeldPackage R i)

/-- The universal input basis is the inverse transport of the actual tensor universal basis. -/
theorem classifiedInputLevelPackage_univ (i : UnitDrinfeldLevel R) :
    classifiedDrinfeldPointsEquiv R M i.val (classifiedInputLevelPackage R M i).B₀
        (classifiedInputLevelPackage R M i).univ =
      (originalClassifiedPullbackPackage R M i).univ :=
  Equiv.apply_symm_apply _ _

/-- Every input classifier is computed from the actual transported point. -/
theorem classifiedInputLevelPackage_classify (i : UnitDrinfeldLevel R)
    {B : Type} [CommRing B] [Algebra T B]
    (x : (projectiveCommGroupScheme M.curve).DrinfeldPoints (R := T) i.val B) :
    (classifiedInputLevelPackage R M i).classify x =
      (originalClassifiedPullbackPackage R M i).classify
        (classifiedDrinfeldPointsEquiv R M i.val B x) := by
  exact LevelModuli.NaturalEquivConstruction.transportPackage_classify
    ((projectiveCommGroupScheme M.curve).drinfeldLevelModuliDatum (R := T) i.val
      (originalMarkedClassifier R M (universalJInvariant R)))
    ((projectiveCommGroupScheme
      (originalMarkedPullback R (originalMarkedClassifier R M)).curve).drinfeldLevelModuliDatum
        (R := T) i.val (originalMarkedClassifier R M (universalJInvariant R)))
    (fun D _ _ => classifiedDrinfeldPointsEquiv R M i.val D)
    (by
      intro D E instD algD instE algE phi y
      exact classifiedDrinfeldPointsEquiv_map R M i.val phi y)
    (originalClassifiedPullbackPackage R M i) x

end VasiuICM.StandardModularIntegralLevelThree
