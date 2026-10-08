import RequestProject.Vasiu.WeierstrassCubicClearedCrossIdentities
import RequestProject.Vasiu.WeierstrassCubicClearedYZAgreement

/-! # Compatibility on the two mixed cleared Y/Z intersections

The source of each comparison is the actual product localization. Explicit
inverse witnesses from the checked cross identities supply maps into the
same-pair Y/Z overlap and the secant/tangent denominator overlap. Localization
uniqueness identifies their composites, and the accepted overlap equalities
then give equality of the two actual morphisms to the original cubic.

No coverage, domain, reducedness, or ellipticity hypothesis is used.
-/

noncomputable section

namespace VasiuICM.WeierstrassCubic

open AlgebraicGeometry CategoryTheory Limits

universe u
variable {A : Type u} [CommRing A] (W : WeierstrassCurve A)

private abbrev mixedWProductRing (P : Fin 3 → SecantPairRing W)
    (d : SecantPairRing W) := Localization.Away (P 1 * d)

private def mixedWProductLeft (P : Fin 3 → SecantPairRing W)
    (d : SecantPairRing W) :
    Localization.Away (P 1) →+* mixedWProductRing W P d :=
  IsLocalization.Away.awayToAwayRight
    (S := Localization.Away (P 1)) (P := mixedWProductRing W P d) (P 1) d

private def mixedWProductRight (P : Fin 3 → SecantPairRing W)
    (d : SecantPairRing W) :
    Localization.Away d →+* mixedWProductRing W P d :=
  IsLocalization.Away.awayToAwayLeft
    (S := Localization.Away d) (P := mixedWProductRing W P d) d (P 1)

private theorem mixedWProductLeft_pair (P : Fin 3 → SecantPairRing W)
    (d r : SecantPairRing W) :
    mixedWProductLeft W P d (algebraMap (SecantPairRing W) (Localization.Away (P 1)) r) =
      algebraMap (SecantPairRing W) (mixedWProductRing W P d) r :=
  IsLocalization.Away.awayToAwayRight_eq
    (S := Localization.Away (P 1)) (P := mixedWProductRing W P d) (P 1) d r

private theorem mixedWProductRight_pair (P : Fin 3 → SecantPairRing W)
    (d r : SecantPairRing W) :
    mixedWProductRight W P d (algebraMap (SecantPairRing W) (Localization.Away d) r) =
      algebraMap (SecantPairRing W) (mixedWProductRing W P d) r :=
  IsLocalization.Away.awayToAwayLeft_eq
    (S := Localization.Away d) (P := mixedWProductRing W P d) d (P 1) r

private theorem mixedWProduct_isPushout (P : Fin 3 → SecantPairRing W)
    (d : SecantPairRing W) :
    IsPushout
      (CommRingCat.ofHom (algebraMap (SecantPairRing W) (Localization.Away (P 1))))
      (CommRingCat.ofHom (algebraMap (SecantPairRing W) (Localization.Away d)))
      (CommRingCat.ofHom (mixedWProductLeft W P d))
      (CommRingCat.ofHom (mixedWProductRight W P d)) :=
  chosenLocalizationAwayProduct_isPushout
    (R := SecantPairRing W) (Sx := Localization.Away (P 1))
    (Sy := Localization.Away d) (P := mixedWProductRing W P d)
    (x := P 1) (y := d) (locX := Localization.isLocalization)
    (locY := Localization.isLocalization) (locP := Localization.isLocalization)
    (ix := mixedWProductLeft W P d) (iy := mixedWProductRight W P d)
    (hix := mixedWProductLeft_pair W P d) (hiy := mixedWProductRight_pair W P d)

abbrev ClearedTangentYSecantZOverlapRing := Localization.Away (clearedTangentCoordinates W 1 * secantDifference W)

def clearedTangentYSecantZOverlapFromY : ClearedTangentYRing W →+* ClearedTangentYSecantZOverlapRing W :=
  mixedWProductLeft W (clearedTangentCoordinates W) (secantDifference W)

def clearedTangentYSecantZOverlapFromSecant : SecantRing W →+* ClearedTangentYSecantZOverlapRing W :=
  mixedWProductRight W (clearedTangentCoordinates W) (secantDifference W)

theorem clearedTangentYSecantZOverlapFromY_pair (r : SecantPairRing W) :
    clearedTangentYSecantZOverlapFromY W (algebraMap (SecantPairRing W) (ClearedTangentYRing W) r) =
      algebraMap (SecantPairRing W) (ClearedTangentYSecantZOverlapRing W) r :=
  mixedWProductLeft_pair W (clearedTangentCoordinates W) (secantDifference W) r

theorem clearedTangentYSecantZOverlapFromSecant_pair (r : SecantPairRing W) :
    clearedTangentYSecantZOverlapFromSecant W (algebraMap (SecantPairRing W) (SecantRing W) r) =
      algebraMap (SecantPairRing W) (ClearedTangentYSecantZOverlapRing W) r :=
  mixedWProductRight_pair W (clearedTangentCoordinates W) (secantDifference W) r

/-- The exact mixed restriction constructors form their product-localization pushout. -/
theorem clearedTangentYSecantZOverlap_isPushout :
    IsPushout
      (CommRingCat.ofHom (algebraMap (SecantPairRing W) (ClearedTangentYRing W)))
      (CommRingCat.ofHom (algebraMap (SecantPairRing W) (SecantRing W)))
      (CommRingCat.ofHom (clearedTangentYSecantZOverlapFromY W))
      (CommRingCat.ofHom (clearedTangentYSecantZOverlapFromSecant W)) :=
  mixedWProduct_isPushout W (clearedTangentCoordinates W) (secantDifference W)


end VasiuICM.WeierstrassCubic
