import RequestProject.Reuse.PuncturedNativeCharts

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
namespace VasiuICM
attribute [local instance] RingHomInvPair.of_ringEquiv

/-- Projectivity is transported only through the produced native base-chart equivalence. -/
theorem nativeOpenBasicChart_finite_projective
    (A : CommRingCat.{u}) (U : (Spec A).Opens) (x : A)
    (hx : PrimeSpectrum.basicOpen x ≤ U) {D : Scheme.{u}} (g : D ⟶ U.toScheme)
    [IsFinite g] [Flat g] [LocallyOfFinitePresentation g] :
    let V : U.toScheme.affineOpens := ⟨U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen x,
      nativeOpenBasicChart_affine A U x hx⟩
    letI := ((g.app V).hom.comp (nativeOpenBasicChartEquiv A U x hx).toRingHom).toAlgebra
    Module.Finite (Localization.Away x) Γ(D,g ⁻¹ᵁ V) ∧
      Module.FinitePresentation (Localization.Away x) Γ(D,g ⁻¹ᵁ V) ∧
      Module.Projective (Localization.Away x) Γ(D,g ⁻¹ᵁ V) := by
  let V : U.toScheme.affineOpens := ⟨U.ι ⁻¹ᵁ PrimeSpectrum.basicOpen x,
    nativeOpenBasicChart_affine A U x hx⟩
  let e := nativeOpenBasicChartEquiv A U x hx
  letI := (g.app V).hom.toAlgebra
  have h := finiteFlat_affineSections_finite_projective g V
  letI : Module.Finite Γ(U,V) Γ(D,g ⁻¹ᵁ V) := h.1
  letI : Module.Projective Γ(U,V) Γ(D,g ⁻¹ᵁ V) := h.2.2
  letI := ((g.app V).hom.comp e.toRingHom).toAlgebra
  letI : Module.Finite (Localization.Away x) Γ(D,g ⁻¹ᵁ V) :=
    RingHom.Finite.comp (show (g.app V).hom.Finite from h.1) e.finite
  let l : Γ(D,g ⁻¹ᵁ V) ≃ₛₗ[RingHomClass.toRingHom e.symm] Γ(D,g ⁻¹ᵁ V) :=
    { Equiv.refl _ with
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro r m
        change (g.app V).hom r * m = (g.app V).hom (e (e.symm r)) * m
        rw [e.apply_symm_apply] }
  letI : Module.Projective (Localization.Away x) Γ(D,g ⁻¹ᵁ V) :=
    Module.Projective.of_ringEquiv e.symm l
  exact ⟨inferInstance, Module.finitePresentation_of_projective _ _, inferInstance⟩

end VasiuICM
#print axioms VasiuICM.nativeOpenBasicChart_finite_projective
