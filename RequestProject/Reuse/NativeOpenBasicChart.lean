import RequestProject.Reuse.NativeAffinePreimageRestriction

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM

variable (A : CommRingCat.{u}) (U : (Spec A).Opens) (x : A)

/-- The actual basic chart inside an open subscheme containing it is affine. -/
theorem nativeOpenBasicChart_affine (hx : PrimeSpectrum.basicOpen x ≤ U) :
    IsAffineOpen (U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen x) := by
  exact (IsAffineOpen.Spec_basicOpen x).preimage_of_isOpenImmersion U.ι
    (by simpa only [Scheme.Opens.opensRange_ι] using! hx)

/-- Canonical Away ring identified with the literal native chart sections. -/
def nativeOpenBasicChartEquiv (hx : PrimeSpectrum.basicOpen x ≤ U) :
    Localization.Away x ≃+* Γ(U,U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen x) := by
  letI : IsIso (U.ι.app (PrimeSpectrum.basicOpen x)) :=
    U.ι.isIso_app _ (by simpa only [Scheme.Opens.opensRange_ι] using! hx)
  exact (IsLocalization.algEquiv (Submonoid.powers x) (Localization.Away x)
    Γ(Spec A,PrimeSpectrum.basicOpen x)).toRingEquiv.trans
      (asIso (U.ι.app (PrimeSpectrum.basicOpen x))).commRingCatIsoToRingEquiv

@[simp]
theorem nativeOpenBasicChartEquiv_algebraMap
    (hx : PrimeSpectrum.basicOpen x ≤ U) (a : A) :
    nativeOpenBasicChartEquiv A U x hx (algebraMap A (Localization.Away x) a) =
      U.ι.app (PrimeSpectrum.basicOpen x)
        (algebraMap A Γ(Spec A,PrimeSpectrum.basicOpen x) a) := by
  simp [nativeOpenBasicChartEquiv]
  rfl

/-- The native g.app algebra is retained after the produced base-ring identification. -/
theorem nativeOpenBasicChartEquiv_app_readback
    (hx : PrimeSpectrum.basicOpen x ≤ U) {D : Scheme.{u}} (g : D ⟶ U.toScheme)
    (a : A) :
    g.app (U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen x)
      (nativeOpenBasicChartEquiv A U x hx (algebraMap A (Localization.Away x) a)) =
    (g ≫ U.ι).app (PrimeSpectrum.basicOpen x)
      (algebraMap A Γ(Spec A,PrimeSpectrum.basicOpen x) a) := by
  rw [nativeOpenBasicChartEquiv_algebraMap]
  rfl

end VasiuICM
#print axioms VasiuICM.nativeOpenBasicChart_affine
#print axioms VasiuICM.nativeOpenBasicChartEquiv
#print axioms VasiuICM.nativeOpenBasicChartEquiv_algebraMap
#print axioms VasiuICM.nativeOpenBasicChartEquiv_app_readback
