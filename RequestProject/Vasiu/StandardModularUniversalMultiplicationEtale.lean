import RequestProject.Crystalline.InvertibleMultiplicationEtale
import RequestProject.Vasiu.StandardModularUniversalMultiplicationFinite
import RequestProject.Vasiu.StandardModularUniversalProjectiveRelativeDimension

/-! # Finite étale intrinsic torsion on the actual universal abelian scheme

The actual Y-chart contains the entire identity section. Together with the
proved relative dimension one, this supplies every premise of the infinitesimal
and differential multiplication theorem. No isogeny or flatness premise is assumed.
-/

noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open AlgebraicGeometry CategoryTheory StandardModularIntegralLevelThree
open WeierstrassCubic WeierstrassCubicYChart

variable (R : Type) [CommRing R]
local instance : (universalCurve R).IsElliptic := universalCurve_isElliptic R

/-- The existing global identity section lies in the genuine Y-chart. -/
theorem universalAbelianScheme_one_range_subset_yChart :
    Set.range (universalAbelianScheme R).one.base ⊆
      Set.range (inputYChartInclusion (universalCurve R)).base := by
  rintro _ ⟨x, rfl⟩
  refine ⟨(Spec.map (CommRingCat.ofHom (yOriginRingHom (universalCurve R)))).base x, ?_⟩
  rfl

theorem universalAbelianScheme_mulByN_etale
    (n : ℕ) (hn : IsUnit (n : CoordinateRing R)) :
    Etale ((universalAbelianScheme R).toCommGroupSchemeOver.mulByN n) := by
  let G := (universalAbelianScheme R).toCommGroupSchemeOver
  haveI : SmoothOfRelativeDimension 1 G.hom :=
    projectiveCurveToBase_smoothOfRelativeDimension R
  exact G.etale_mulByN_of_isUnit_of_affineUnitNeighborhood
    (CommRingCat.of (YAffineRing (universalCurve R)))
    (inputYChartInclusion (universalCurve R))
    (inputYChartInclusion_over (universalCurve R))
    (universalAbelianScheme_one_range_subset_yChart R) 1 n hn

theorem universalAbelianScheme_mulByN_flat
    (n : ℕ) (hn : IsUnit (n : CoordinateRing R)) :
    Flat ((universalAbelianScheme R).toCommGroupSchemeOver.mulByN n) := by
  haveI := universalAbelianScheme_mulByN_etale R n hn
  infer_instance

/-- The genuine kernel structure map is the base change of the same multiplier. -/
theorem universalAbelianScheme_torsion_etale
    (n : ℕ) (hn : IsUnit (n : CoordinateRing R)) :
    Etale ((universalAbelianScheme R).torsion n).hom := by
  haveI := universalAbelianScheme_mulByN_etale R n hn
  change Etale (Limits.pullback.snd
    ((universalAbelianScheme R).toCommGroupSchemeOver.mulByN n)
    (universalAbelianScheme R).one)
  infer_instance

theorem universalAbelianScheme_torsion_finiteEtale
    (n : ℕ) (hn : IsUnit (n : CoordinateRing R)) :
    IsFinite ((universalAbelianScheme R).torsion n).hom ∧
      Etale ((universalAbelianScheme R).torsion n).hom :=
  ⟨universalAbelianScheme_torsion_isFinite R n hn,
    universalAbelianScheme_torsion_etale R n hn⟩

theorem universalAbelianScheme_torsion_finiteLocallyFree
    (n : ℕ) (hn : IsUnit (n : CoordinateRing R)) :
    IsFiniteLocallyFreeMorphism ((universalAbelianScheme R).torsion n).hom := by
  haveI := universalAbelianScheme_torsion_etale R n hn
  exact ⟨universalAbelianScheme_torsion_isFinite R n hn, inferInstance, inferInstance⟩

/-- The existing finite-flat prime-power boundary is discharged whenever the prime
is invertible in the actual base. The noninvertible residue-characteristic case
is not covered by this theorem. -/
theorem universalAbelianScheme_primePowerTorsion_finiteLocallyFree
    (p : ℕ) (hp : IsUnit (p : CoordinateRing R)) :
    AbelianSchemeTorsionFiniteFlatTheorem (universalAbelianScheme R) p := by
  intro _ k
  apply universalAbelianScheme_torsion_finiteLocallyFree R (p ^ k)
  simpa only [Nat.cast_pow] using! hp.pow k

theorem rationalUniversalAbelianScheme_torsion_finiteEtale
    (n : ℕ) (hn : 0 < n) :
    IsFinite ((universalAbelianScheme ℚ).torsion n).hom ∧
      Etale ((universalAbelianScheme ℚ).torsion n).hom := by
  apply universalAbelianScheme_torsion_finiteEtale ℚ n
  apply coordinateRing_natCast_isUnit ℚ n
  exact isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn))

end VasiuICM.StandardModularUniversalProjectiveCurve
