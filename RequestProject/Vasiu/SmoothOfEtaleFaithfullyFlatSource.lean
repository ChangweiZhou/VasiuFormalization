import RequestProject.Vasiu.OriginalSmoothSourceGlobalTestLift

/-! Genuine smoothness descent along an étale faithfully flat SOURCE algebra.
The infinitesimal lift is constructed from the original smooth source, the actual
lifted cover, coefficient cocycle correction, and faithfully-flat descent.
No global lift, cotangent projectivity, or target smoothness is assumed. -/
noncomputable section
namespace VasiuICM.EtaleDeformation
universe u
variable (R B A : Type u) [CommRing R] [CommRing B] [CommRing A]
variable [Algebra R B] [Algebra R A] [Algebra B A] [IsScalarTower R B A]
variable [Algebra.FinitePresentation R B] [Algebra.Etale B A]
variable [Module.FaithfullyFlat B A] [Algebra.Smooth R A]

include A

theorem formallySmooth_of_etale_faithfullyFlat_source : Algebra.FormallySmooth R B := by
  apply Algebra.FormallySmooth.iff_comp_surjective.mpr
  intro C _ _ I hI φ
  exact originalSmoothSource_exists_global_test_lift R B A C I hI φ

theorem smooth_of_etale_faithfullyFlat_source : Algebra.Smooth R B := by
  letI : Algebra.FormallySmooth R B := formallySmooth_of_etale_faithfullyFlat_source R B A
  exact { formallySmooth := inferInstance, finitePresentation := inferInstance }

end VasiuICM.EtaleDeformation
#print axioms VasiuICM.EtaleDeformation.formallySmooth_of_etale_faithfullyFlat_source
#print axioms VasiuICM.EtaleDeformation.smooth_of_etale_faithfullyFlat_source
