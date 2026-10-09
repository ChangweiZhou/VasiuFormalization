import RequestProject.Crystalline.InvertibleMultiplicationQuasiFinite
import RequestProject.Vasiu.StandardModularUniversalIsogenyInput

/-!
# Finiteness of invertible multiplication on the universal abelian scheme

The imported donor proof is applied to the actual constructed universal group
scheme. No finite or quasi-finite multiplication hypothesis is supplied.
Flatness, and thus the full IsogenyTheorem conclusion, is still a separate port.
-/

noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open AlgebraicGeometry CategoryTheory StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]

theorem universalAbelianScheme_mulByN_locallyQuasiFinite
    (n : ℕ) (hn : IsUnit (n : CoordinateRing R)) :
    LocallyQuasiFinite ((universalAbelianScheme R).toCommGroupSchemeOver.mulByN n) :=
  (universalAbelianScheme R).toCommGroupSchemeOver.locallyQuasiFinite_mulByN_of_isUnit n hn

theorem universalAbelianScheme_mulByN_isFinite
    (n : ℕ) (hn : IsUnit (n : CoordinateRing R)) :
    IsFinite ((universalAbelianScheme R).toCommGroupSchemeOver.mulByN n) :=
  (universalAbelianScheme R).toCommGroupSchemeOver.isFinite_mulByN_of_isUnit n hn

/-- Finiteness of the actual intrinsic n-torsion group scheme over the actual
modular coordinate algebra. -/
theorem universalAbelianScheme_torsion_isFinite
    (n : ℕ) (hn : IsUnit (n : CoordinateRing R)) :
    IsFinite ((universalAbelianScheme R).torsion n).hom :=
  (universalAbelianScheme R).toCommGroupSchemeOver.isFinite_torsion_of_isUnit n hn

/-- In particular, every positive multiplier is finite on the rational model. -/
theorem rationalUniversalAbelianScheme_mulByN_isFinite
    (n : ℕ) (hn : 0 < n) :
    IsFinite ((universalAbelianScheme ℚ).toCommGroupSchemeOver.mulByN n) := by
  apply universalAbelianScheme_mulByN_isFinite ℚ n
  apply coordinateRing_natCast_isUnit ℚ n
  exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))

/-- Every positive intrinsic n-torsion scheme is finite on the rational model. -/
theorem rationalUniversalAbelianScheme_torsion_isFinite
    (n : ℕ) (hn : 0 < n) :
    IsFinite ((universalAbelianScheme ℚ).torsion n).hom := by
  apply universalAbelianScheme_torsion_isFinite ℚ n
  apply coordinateRing_natCast_isUnit ℚ n
  exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))

end VasiuICM.StandardModularUniversalProjectiveCurve

