import RequestProject.Vasiu.WeierstrassCubicGeometricDrinfeldBasis
import RequestProject.Vasiu.StandardModularUniversalMultiplicationEtale

/-! # Arbitrary invertible geometric bases on the actual universal family

This is the geometric seed only: the original intrinsic graph-ideal full basis
above the given coefficient map. No prescribed lower marking, transition, or
prime-to-p tower identification is asserted. The native arbitrary-level provider
constructs the basis from genuine geometric torsion, not an assumed rank.
-/

noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
open StandardModularIntegralLevelThree

variable (R : Type) [CommRing R]
local instance : (universalCurve R).IsElliptic := universalCurve_isElliptic R

/-- A genuine intrinsic basis exists above every geometric coefficient point. -/
theorem universalAbelianScheme_exists_arbitrary_geometricBasis
    (n : ℕ) (hn : IsUnit (n : CoordinateRing R))
    {K : Type} [Field K] [IsAlgClosed K] (f : CoordinateRing R →+* K) :
    ∃ P Q : SchemeHomOver (Spec.map (CommRingCat.ofHom f))
      (universalAbelianScheme R).hom,
      (universalAbelianScheme R).toCommGroupSchemeOver.IsDrinfeldBasisOver n
        (Spec.map (CommRingCat.ofHom f)) P Q := by
  classical
  haveI : IsSeparated (WeierstrassCubic.projectiveCommGroupScheme
      (universalCurve R)).hom :=
    inferInstanceAs (IsSeparated (universalAbelianScheme R).hom)
  haveI : IsFinite ((WeierstrassCubic.projectiveCommGroupScheme
      (universalCurve R)).torsion n).hom :=
    universalAbelianScheme_torsion_isFinite R n hn
  haveI : Etale ((WeierstrassCubic.projectiveCommGroupScheme
      (universalCurve R)).torsion n).hom :=
    universalAbelianScheme_torsion_etale R n hn
  have hnK : (n : K) ≠ 0 := by
    have hunit : IsUnit (n : K) := by simpa only [map_natCast] using! hn.map f
    exact hunit.ne_zero
  exact WeierstrassCubic.exists_geometricDrinfeldBasis (universalCurve R) f n hnK

end VasiuICM.StandardModularUniversalProjectiveCurve

#print axioms VasiuICM.StandardModularUniversalProjectiveCurve.universalAbelianScheme_exists_arbitrary_geometricBasis
