import RequestProject.Reuse.PuncturedNativeCharts

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

 theorem nativeOpenBasicChart_basicOpen (A : CommRingCat.{u})
    (U : (Spec A).Opens) (x y : A) (hx : PrimeSpectrum.basicOpen x ≤ U) :
    U.toScheme.basicOpen (nativeOpenBasicChartEquiv A U x hx
      (algebraMap A (Localization.Away x) y)) =
      U.ι ⁻¹ᵁ (PrimeSpectrum.basicOpen x ⊓ PrimeSpectrum.basicOpen y) := by
  rw [nativeOpenBasicChartEquiv_algebraMap, ← Scheme.preimage_basicOpen]
  rw [IsAffineOpen.algebraMap_Spec_obj]
  change U.ι ⁻¹ᵁ (Spec A).basicOpen
    ((Spec A).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso A).inv y)) = _
  rw [Scheme.basicOpen_res]
  simp only [← basicOpen_eq_of_affine]

 theorem pairLeftChart_basicOpen (A : CommRingCat.{u}) (x y : A) :
    (pairOpen A x y).toScheme.basicOpen
      (pairLeftChartEquiv A x y (algebraMap A (Localization.Away x) y)) =
      (pairLeftAffine A x y : (pairOpen A x y).toScheme.Opens) ⊓
        (pairRightAffine A x y : (pairOpen A x y).toScheme.Opens) := by
  exact nativeOpenBasicChart_basicOpen A _ x y le_sup_left

 theorem pairRightChart_basicOpen (A : CommRingCat.{u}) (x y : A) :
    (pairOpen A x y).toScheme.basicOpen
      (pairRightChartEquiv A x y (algebraMap A (Localization.Away y) x)) =
      (pairLeftAffine A x y : (pairOpen A x y).toScheme.Opens) ⊓
        (pairRightAffine A x y : (pairOpen A x y).toScheme.Opens) := by
  have h := nativeOpenBasicChart_basicOpen A (pairOpen A x y) y x le_sup_right
  simpa only [inf_comm] using! h


def pairOverlapAffine (A : CommRingCat.{u}) (x y : A) :
    (pairOpen A x y).toScheme.affineOpens :=
  ⟨(pairOpen A x y).ι ⁻¹ᵁ PrimeSpectrum.basicOpen (x*y),
    nativeOpenBasicChart_affine A _ (x*y)
      ((PrimeSpectrum.basicOpen_mul x y).trans_le (inf_le_left.trans le_sup_left))⟩

theorem pairOverlap_eq_intersection (A : CommRingCat.{u}) (x y : A) :
    (pairOverlapAffine A x y : (pairOpen A x y).toScheme.Opens) =
      (pairLeftAffine A x y : (pairOpen A x y).toScheme.Opens) ⊓
      (pairRightAffine A x y : (pairOpen A x y).toScheme.Opens) := by
  dsimp only [pairOverlapAffine, pairLeftAffine, pairRightAffine]
  rw [PrimeSpectrum.basicOpen_mul]
  rfl

def pairOverlapChartEquiv (A : CommRingCat.{u}) (x y : A) :
    Localization.Away (x*y) ≃+* Γ(pairOpen A x y, pairOverlapAffine A x y) :=
  nativeOpenBasicChartEquiv A _ (x*y)
    ((PrimeSpectrum.basicOpen_mul x y).trans_le (inf_le_left.trans le_sup_left))

end VasiuICM
#print axioms VasiuICM.nativeOpenBasicChart_basicOpen
#print axioms VasiuICM.pairLeftChart_basicOpen
#print axioms VasiuICM.pairRightChart_basicOpen

#print axioms VasiuICM.pairOverlap_eq_intersection
#print axioms VasiuICM.pairOverlapChartEquiv
