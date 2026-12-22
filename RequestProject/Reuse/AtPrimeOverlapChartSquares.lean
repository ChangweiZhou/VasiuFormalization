import RequestProject.Reuse.AtPrimeOverlapChartValue
import RequestProject.Reuse.NativeChartRestrictionSquare
import RequestProject.Reuse.NativeChartValueLocalization
import RequestProject.Reuse.DoubleAwayLeftInjection
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM
variable (R : Type) [CommRing R] (q : Ideal R) [q.IsPrime]
variable (x y : Localization.AtPrime q)

theorem atPrimeLeftChartValue_overlap_basicOpen :
    (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme.basicOpen
      (atPrimeLeftChartValue R q x y (algebraMap _ (Localization.Away x) y)) =
    (pairOverlapAffine (CommRingCat.of (Localization.AtPrime q)) x y :
      (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme.Opens) :=
  nativeChartValue_basicOpen (Localization.AtPrime q) _ x y
    (atPrimeLeftChartValue R q x y) (atPrimeLeftChartValue_algebraMap R q x y)

theorem atPrimeRightChartValue_overlap_basicOpen :
    (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme.basicOpen
      (atPrimeRightChartValue R q x y (algebraMap _ (Localization.Away y) x)) =
    (pairOverlapAffine (CommRingCat.of (Localization.AtPrime q)) x y :
      (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y).toScheme.Opens) := by
  have h := nativeChartValue_basicOpen (Localization.AtPrime q)
    (pairOpen (CommRingCat.of (Localization.AtPrime q)) x y) y x
    (atPrimeRightChartValue R q x y) (atPrimeRightChartValue_algebraMap R q x y)
  simpa only [mul_comm] using! h

theorem atPrimeLeftChartValue_overlap_square :
    let A := CommRingCat.of (Localization.AtPrime q)
    let U := pairOpen A x y
    let h : PrimeSpectrum.basicOpen (x*y) ≤ PrimeSpectrum.basicOpen x :=
      (PrimeSpectrum.basicOpen_mul x y).trans_le inf_le_left
    (U.toScheme.presheaf.map (homOfLE (U.ι.preimage_mono h)).op).hom.comp
      (atPrimeLeftChartValue R q x y).toRingHom =
    (atPrimeOverlapChartValue R q x y).toRingHom.comp
      (IsLocalization.Away.awayToAwayRight
        (S := Localization.Away x) (P := Localization.Away (x*y)) x y) := by
  dsimp only
  apply nativeChartValue_restriction (Localization.AtPrime q)
  · exact (PrimeSpectrum.basicOpen_mul x y).trans_le inf_le_left
  · intro a
    exact IsLocalization.Away.awayToAwayRight_eq x y a
  · exact atPrimeLeftChartValue_algebraMap R q x y
  · exact atPrimeOverlapChartValue_algebraMap R q x y

theorem atPrimeRightChartValue_overlap_square :
    let A := CommRingCat.of (Localization.AtPrime q)
    let U := pairOpen A x y
    let h : PrimeSpectrum.basicOpen (x*y) ≤ PrimeSpectrum.basicOpen y :=
      (PrimeSpectrum.basicOpen_mul x y).trans_le inf_le_right
    (U.toScheme.presheaf.map (homOfLE (U.ι.preimage_mono h)).op).hom.comp
      (atPrimeRightChartValue R q x y).toRingHom =
    (atPrimeOverlapChartValue R q x y).toRingHom.comp
      (IsLocalization.Away.awayToAwayLeft
        (S := Localization.Away y) (P := Localization.Away (x*y)) y x) := by
  dsimp only
  apply nativeChartValue_restriction (Localization.AtPrime q)
  · exact (PrimeSpectrum.basicOpen_mul x y).trans_le inf_le_right
  · intro a
    exact IsLocalization.Away.awayToAwayLeft_eq y x a
  · exact atPrimeRightChartValue_algebraMap R q x y
  · exact atPrimeOverlapChartValue_algebraMap R q x y
end VasiuICM
#print axioms VasiuICM.atPrimeLeftChartValue_overlap_basicOpen
#print axioms VasiuICM.atPrimeRightChartValue_overlap_basicOpen
#print axioms VasiuICM.atPrimeLeftChartValue_overlap_square
#print axioms VasiuICM.atPrimeRightChartValue_overlap_square
