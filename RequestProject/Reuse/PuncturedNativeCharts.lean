import RequestProject.Reuse.NativeOpenBasicChart
import RequestProject.Reuse.LocalPairPuncturedCover

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM
variable (A : CommRingCat.{u}) (x y : A)

def pairOpen : (Spec A).Opens := PrimeSpectrum.basicOpen x ⊔ PrimeSpectrum.basicOpen y

def pairLeftAffine : (pairOpen A x y).toScheme.affineOpens :=
  ⟨(pairOpen A x y).ι ⁻¹ᵁ PrimeSpectrum.basicOpen x,
    nativeOpenBasicChart_affine A _ x le_sup_left⟩

def pairRightAffine : (pairOpen A x y).toScheme.affineOpens :=
  ⟨(pairOpen A x y).ι ⁻¹ᵁ PrimeSpectrum.basicOpen y,
    nativeOpenBasicChart_affine A _ y le_sup_right⟩

def pairLeftChartEquiv : Localization.Away x ≃+* Γ(pairOpen A x y,pairLeftAffine A x y) :=
  nativeOpenBasicChartEquiv A _ x le_sup_left

def pairRightChartEquiv : Localization.Away y ≃+* Γ(pairOpen A x y,pairRightAffine A x y) :=
  nativeOpenBasicChartEquiv A _ y le_sup_right

theorem pairOpen_eq_punctured [IsLocalRing A]
    (hm : IsLocalRing.maximalIdeal A = Ideal.span ({x,y} : Set A)) :
    (pairOpen A x y : Set (Spec A)) = {q | q ≠ IsLocalRing.closedPoint A} :=
  localPair_basicOpen_punctured x y hm

theorem pairLeftChart_app_readback {D : Scheme.{u}} (g : D ⟶ (pairOpen A x y).toScheme)
    (a : A) :
    g.app (pairLeftAffine A x y) (pairLeftChartEquiv A x y
      (algebraMap A (Localization.Away x) a)) =
    (g ≫ (pairOpen A x y).ι).app (PrimeSpectrum.basicOpen x)
      (algebraMap A Γ(Spec A,PrimeSpectrum.basicOpen x) a) :=
  nativeOpenBasicChartEquiv_app_readback A _ x le_sup_left g a

theorem pairRightChart_app_readback {D : Scheme.{u}} (g : D ⟶ (pairOpen A x y).toScheme)
    (a : A) :
    g.app (pairRightAffine A x y) (pairRightChartEquiv A x y
      (algebraMap A (Localization.Away y) a)) =
    (g ≫ (pairOpen A x y).ι).app (PrimeSpectrum.basicOpen y)
      (algebraMap A Γ(Spec A,PrimeSpectrum.basicOpen y) a) :=
  nativeOpenBasicChartEquiv_app_readback A _ y le_sup_right g a

end VasiuICM
#print axioms VasiuICM.pairLeftChartEquiv
#print axioms VasiuICM.pairRightChartEquiv
#print axioms VasiuICM.pairOpen_eq_punctured
#print axioms VasiuICM.pairLeftChart_app_readback
#print axioms VasiuICM.pairRightChart_app_readback
