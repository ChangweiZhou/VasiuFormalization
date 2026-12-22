import RequestProject.Vasiu.WeierstrassCubicTorsionCoefficient
import RequestProject.Vasiu.WeierstrassCubicIntrinsicFieldTorsion
import RequestProject.Crystalline.FiniteEtaleSchemeGeometricCardinality
import RequestProject.Vasiu.StandardModularUniversalMultiplicationEtale

/-! # Actual geometric fibre rank of universal intrinsic torsion

The kernel is the original multiplication-by-n pullback. Its coefficient
square identifies its geometric sections with the already counted field
kernel; finite étaleness then reads this count as actual fibre-algebra rank.
-/

noncomputable section
namespace VasiuICM.StandardModularUniversalProjectiveCurve
open AlgebraicGeometry CategoryTheory Limits NeronModelInfra
open StandardModularIntegralLevelThree WeierstrassCubic

variable (R : Type) [CommRing R]
local instance : (universalCurve R).IsElliptic := universalCurve_isElliptic R

/-- Every geometric point sees n² sections of the original intrinsic kernel. -/
theorem universalAbelianScheme_torsion_geometricSections_card
    (n : ℕ) (hn : IsUnit (n : CoordinateRing R))
    {K : Type} [Field K] [DecidableEq K] [IsAlgClosed K]
    (f : CoordinateRing R →+* K) :
    Nat.card (SchemeHomOver (Spec.map (CommRingCat.ofHom f))
      ((universalAbelianScheme R).torsion n).hom) = n ^ 2 := by
  have hnK : (n : K) ≠ 0 := by
    have hunit : IsUnit (n : K) := by simpa only [map_natCast] using! hn.map f
    exact hunit.ne_zero
  let H := projectiveTorsionCoefficient_isPullback (universalCurve R) f n
  have e := schemeHomOverPullbackEquiv
    (projectiveTorsionCoefficientMap (universalCurve R) f n)
    ((projectiveCommGroupScheme ((universalCurve R).map f)).torsion n).hom
    ((projectiveCommGroupScheme (universalCurve R)).torsion n).hom
    (Spec.map (CommRingCat.ofHom f)) H (𝟙 _)
  have hc := intrinsicFieldTorsionSection_card ((universalCurve R).map f) n hnK
  simpa only [Category.id_comp] using! (Nat.card_congr e).symm.trans hc

/-- The literal fibre's canonical coordinate algebra has rank n². -/
theorem universalAbelianScheme_torsion_geometricFibre_rank
    (n : ℕ) (hn : IsUnit (n : CoordinateRing R))
    {K : Type} [Field K] [DecidableEq K] [IsAlgClosed K]
    (f : CoordinateRing R →+* K) :
    Module.finrank K (finiteSchemeCoordinateRing
      (pullback.snd ((universalAbelianScheme R).torsion n).hom
        (Spec.map (CommRingCat.ofHom f)))) = n ^ 2 := by
  haveI := universalAbelianScheme_torsion_isFinite R n hn
  haveI := universalAbelianScheme_torsion_etale R n hn
  rw [finiteEtale_geometricFibre_rank]
  exact universalAbelianScheme_torsion_geometricSections_card R n hn f

/-- The fibre rank statement applies to every geometric base morphism. -/
theorem universalAbelianScheme_torsion_geometricFibre_rank_of_morphism
    (n : ℕ) (hn : IsUnit (n : CoordinateRing R))
    {K : Type} [Field K] [IsAlgClosed K]
    (s : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (CoordinateRing R))) :
    Module.finrank K (finiteSchemeCoordinateRing
      (pullback.snd ((universalAbelianScheme R).torsion n).hom s)) = n ^ 2 := by
  classical
  let f := (Spec.preimage s).hom
  have hf : Spec.map (CommRingCat.ofHom f) = s := Spec.map_preimage s
  rw [← hf]
  exact universalAbelianScheme_torsion_geometricFibre_rank R n hn f

end VasiuICM.StandardModularUniversalProjectiveCurve
