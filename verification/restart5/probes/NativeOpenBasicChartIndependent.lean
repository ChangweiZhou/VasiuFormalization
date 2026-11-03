import RequestProject.Reuse.NativeOpenBasicChart
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM
variable (A : CommRingCat.{u}) (U : (Spec A).Opens) (x : A)
example (hx : PrimeSpectrum.basicOpen x ≤ U) : Localization.Away x ≃+* Γ(U,U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen x) := nativeOpenBasicChartEquiv A U x hx
example (hx : PrimeSpectrum.basicOpen x ≤ U) : IsAffineOpen (U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen x) := nativeOpenBasicChart_affine A U x hx
end VasiuICM
#check VasiuICM.nativeOpenBasicChart_affine
#print axioms VasiuICM.nativeOpenBasicChart_affine
#check VasiuICM.nativeOpenBasicChartEquiv
#print axioms VasiuICM.nativeOpenBasicChartEquiv
#check VasiuICM.nativeOpenBasicChartEquiv_algebraMap
#print axioms VasiuICM.nativeOpenBasicChartEquiv_algebraMap
#check VasiuICM.nativeOpenBasicChartEquiv_app_readback
#print axioms VasiuICM.nativeOpenBasicChartEquiv_app_readback
