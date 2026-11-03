import RequestProject.Reuse.NativeChartProjective

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM
attribute [local instance] RingHomInvPair.of_ringEquiv

/-- Projectivity is transported only through the produced native base-chart equivalence. -/
example
    (A : CommRingCat.{u}) (U : (Spec A).Opens) (x : A)
    (hx : PrimeSpectrum.basicOpen x ≤ U) {D : Scheme.{u}} (g : D ⟶ U.toScheme)
    [IsFinite g] [Flat g] [LocallyOfFinitePresentation g] :
    let V : U.toScheme.affineOpens := ⟨U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen x,
      nativeOpenBasicChart_affine A U x hx⟩
    letI := ((g.app V).hom.comp (nativeOpenBasicChartEquiv A U x hx).toRingHom).toAlgebra
    Module.Finite (Localization.Away x) Γ(D,g ⁻¹ᵁ V) ∧
      Module.FinitePresentation (Localization.Away x) Γ(D,g ⁻¹ᵁ V) ∧
      Module.Projective (Localization.Away x) Γ(D,g ⁻¹ᵁ V) := nativeOpenBasicChart_finite_projective A U x hx g

end VasiuICM
#print axioms VasiuICM.nativeOpenBasicChart_finite_projective
