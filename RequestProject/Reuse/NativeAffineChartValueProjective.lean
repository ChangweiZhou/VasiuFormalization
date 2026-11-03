import RequestProject.Reuse.FiniteFlatAffineSections
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
attribute [local instance] RingHomInvPair.of_ringEquiv

/-- Transport the produced native module only through the supplied chart value.
Actual applications use the already constructed original-map-preserving chart. -/
theorem nativeAffineSections_viaChartValue_finite_projective
    {T D : Scheme.{u}} (g : D ⟶ T)
    [IsFinite g] [Flat g] [LocallyOfFinitePresentation g]
    (V : T.affineOpens) (A : Type u) [CommRing A] (e : A ≃+* Γ(T,V)) :
    letI := ((g.app V).hom.comp e.toRingHom).toAlgebra
    Module.Finite A Γ(D,g ⁻¹ᵁ V) ∧
      Module.FinitePresentation A Γ(D,g ⁻¹ᵁ V) ∧
      Module.Projective A Γ(D,g ⁻¹ᵁ V) := by
  letI := (g.app V).hom.toAlgebra
  have h := finiteFlat_affineSections_finite_projective g V
  letI : Module.Finite Γ(T,V) Γ(D,g ⁻¹ᵁ V) := h.1
  letI : Module.Projective Γ(T,V) Γ(D,g ⁻¹ᵁ V) := h.2.2
  letI := ((g.app V).hom.comp e.toRingHom).toAlgebra
  letI : Module.Finite A Γ(D,g ⁻¹ᵁ V) :=
    RingHom.Finite.comp (show (g.app V).hom.Finite from h.1) e.finite
  let l : Γ(D,g ⁻¹ᵁ V) ≃ₛₗ[RingHomClass.toRingHom e.symm] Γ(D,g ⁻¹ᵁ V) :=
    { Equiv.refl _ with
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro r m
        change (g.app V).hom r * m = (g.app V).hom (e (e.symm r)) * m
        rw [e.apply_symm_apply] }
  letI : Module.Projective A Γ(D,g ⁻¹ᵁ V) := Module.Projective.of_ringEquiv e.symm l
  exact ⟨inferInstance, Module.finitePresentation_of_projective _ _, inferInstance⟩

theorem nativeAffineSections_viaChartValue_algebraMap
    {T D : Scheme.{u}} (g : D ⟶ T) (V : T.affineOpens)
    (A : Type u) [CommRing A] (e : A ≃+* Γ(T,V)) (a : A) :
    letI := ((g.app V).hom.comp e.toRingHom).toAlgebra
    algebraMap A Γ(D,g ⁻¹ᵁ V) a = (g.app V).hom (e a) := rfl

theorem nativeAffineSections_viaChartValue_smul
    {T D : Scheme.{u}} (g : D ⟶ T) (V : T.affineOpens)
    (A : Type u) [CommRing A] (e : A ≃+* Γ(T,V)) (a : A) (m : Γ(D,g ⁻¹ᵁ V)) :
    letI := ((g.app V).hom.comp e.toRingHom).toAlgebra
    a • m = (g.app V).hom (e a) * m := rfl
end VasiuICM
#print axioms VasiuICM.nativeAffineSections_viaChartValue_finite_projective
#print axioms VasiuICM.nativeAffineSections_viaChartValue_algebraMap
#print axioms VasiuICM.nativeAffineSections_viaChartValue_smul
