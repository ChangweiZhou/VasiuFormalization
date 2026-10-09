import RequestProject.Crystalline.IntrinsicDrinfeldLevelModuliPackage
import RequestProject.Vasiu.StandardModularUniversalDrinfeldBasisRepresentation

/-! # The genuine fixed-level moduli package of the universal curve

The point functor is the intrinsic divisor-basis functor and its distinguished
coordinate is the actual universal curve's j-invariant. At any invertible level
at least two, the package is represented by a finite algebra over the original
universal-family coefficient ring.
-/

noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open AlgebraicGeometry CategoryTheory StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]

def universalJInvariant : CoordinateRing R := by
  letI := universalCurve_isElliptic R
  exact (universalCurve R).j

def universalDrinfeldLevelModuliDatum (n : ℕ) :
    LevelModuli.LevelModuliDatum (CoordinateRing R) :=
  (universalAbelianScheme R).toCommGroupSchemeOver.drinfeldLevelModuliDatum n
    (universalJInvariant R)

theorem exists_finite_universalDrinfeldLevelModuliPackage
    (n : ℕ) (hn : 2 ≤ n) (hnunit : IsUnit (n : CoordinateRing R)) :
    ∃ P : LevelModuli.LevelModuliPackageAbs (CoordinateRing R)
      (universalDrinfeldLevelModuliDatum R n), Module.Finite (CoordinateRing R) P.B₀ := by
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  haveI : SmoothOfRelativeDimension 1 G.hom :=
    projectiveCurveToBase_smoothOfRelativeDimension R
  haveI : IsFinite (G.torsion n).hom :=
    universalAbelianScheme_torsion_isFinite R n hnunit
  haveI : Etale (G.torsion n).hom :=
    universalAbelianScheme_torsion_etale R n hnunit
  exact G.exists_finite_drinfeldLevelModuliPackage n hn (universalJInvariant R)

end VasiuICM.StandardModularUniversalProjectiveCurve
