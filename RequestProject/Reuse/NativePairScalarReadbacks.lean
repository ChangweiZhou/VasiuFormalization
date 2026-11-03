import RequestProject.Reuse.NativeChartRestrictionSquare
import RequestProject.Reuse.NativeSpecCechPair
import RequestProject.Reuse.NativePairPreimageCover
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM
variable (A : CommRingCat.{u}) (x y : A)

theorem pairLeftChartEquiv_numerator (a : A) :
    pairLeftChartEquiv A x y (algebraMap A _ a) =
      (pairOpen A x y).ι.app (PrimeSpectrum.basicOpen x)
        (((Scheme.ΓSpecIso A).inv ≫ (Spec A).presheaf.map (homOfLE le_top).op).hom a) := by
  have hnative := nativeOpenBasicChartEquiv_algebraMap A (pairOpen A x y) x le_sup_left a
  rw [IsAffineOpen.algebraMap_Spec_obj] at hnative
  exact hnative

theorem pairRightChartEquiv_numerator (a : A) :
    pairRightChartEquiv A x y (algebraMap A _ a) =
      (pairOpen A x y).ι.app (PrimeSpectrum.basicOpen y)
        (((Scheme.ΓSpecIso A).inv ≫ (Spec A).presheaf.map (homOfLE le_top).op).hom a) := by
  have hnative := nativeOpenBasicChartEquiv_algebraMap A (pairOpen A x y) y le_sup_right a
  rw [IsAffineOpen.algebraMap_Spec_obj] at hnative
  exact hnative

theorem pairOverlapChartEquiv_numerator (a : A) :
    pairOverlapChartEquiv A x y (algebraMap A _ a) =
      (pairOpen A x y).ι.app (PrimeSpectrum.basicOpen (x*y))
        (((Scheme.ΓSpecIso A).inv ≫ (Spec A).presheaf.map (homOfLE le_top).op).hom a) := by
  have hnative := nativeOpenBasicChartEquiv_algebraMap A (pairOpen A x y) (x*y) ((PrimeSpectrum.basicOpen_mul x y).trans_le (inf_le_left.trans le_sup_left)) a
  rw [IsAffineOpen.algebraMap_Spec_obj] at hnative
  exact hnative

theorem pairLeftChartEquiv_overlap_square :
    let U := pairOpen A x y
    let h : PrimeSpectrum.basicOpen (x*y) ≤ PrimeSpectrum.basicOpen x :=
      (PrimeSpectrum.basicOpen_mul x y).trans_le inf_le_left
    (U.toScheme.presheaf.map (homOfLE (U.ι.preimage_mono h)).op).hom.comp
      (pairLeftChartEquiv A x y).toRingHom =
    (pairOverlapChartEquiv A x y).toRingHom.comp
      (IsLocalization.Away.awayToAwayRight
        (S := Localization.Away x) (P := Localization.Away (x*y)) x y) := by
  dsimp only
  apply nativeChartValue_restriction A
  · exact (PrimeSpectrum.basicOpen_mul x y).trans_le inf_le_left
  · intro a
    exact IsLocalization.Away.awayToAwayRight_eq x y a
  · exact pairLeftChartEquiv_numerator A x y
  · exact pairOverlapChartEquiv_numerator A x y

theorem pairRightChartEquiv_overlap_square :
    let U := pairOpen A x y
    let h : PrimeSpectrum.basicOpen (x*y) ≤ PrimeSpectrum.basicOpen y :=
      (PrimeSpectrum.basicOpen_mul x y).trans_le inf_le_right
    (U.toScheme.presheaf.map (homOfLE (U.ι.preimage_mono h)).op).hom.comp
      (pairRightChartEquiv A x y).toRingHom =
    (pairOverlapChartEquiv A x y).toRingHom.comp
      (IsLocalization.Away.awayToAwayLeft
        (S := Localization.Away y) (P := Localization.Away (x*y)) y x) := by
  dsimp only
  apply nativeChartValue_restriction A
  · exact (PrimeSpectrum.basicOpen_mul x y).trans_le inf_le_right
  · intro a
    exact IsLocalization.Away.awayToAwayLeft_eq y x a
  · exact pairRightChartEquiv_numerator A x y
  · exact pairOverlapChartEquiv_numerator A x y
end VasiuICM
#print axioms VasiuICM.pairLeftChartEquiv_numerator
#print axioms VasiuICM.pairRightChartEquiv_numerator
#print axioms VasiuICM.pairOverlapChartEquiv_numerator
#print axioms VasiuICM.pairLeftChartEquiv_overlap_square
#print axioms VasiuICM.pairRightChartEquiv_overlap_square
