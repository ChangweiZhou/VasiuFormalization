import RequestProject.Vasiu.AffineTargetMapEventuallyClosedImmersion

/-! Actual source hypotheses on the preimage of an affine target chart.
Quasi-compactness is proved from the SAME morphism, not assumed for the open. -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable {D : Type u} [CommRing D] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (.of D)) (q : Y ⟶ Spec (.of D))
  (f : X ⟶ Y) (hf : f ≫ q = p)

include hf in
theorem affineTargetRestriction_source_properties
    [QuasiCompact p] [QuasiSeparated p] [LocallyOfFinitePresentation p]
    [QuasiSeparated q] (U : Y.Opens) (hU : IsAffineOpen U) :
    QuasiCompact ((f ⁻¹ᵁ U).ι ≫ p) ∧
      QuasiSeparated ((f ⁻¹ᵁ U).ι ≫ p) ∧
      LocallyOfFinitePresentation ((f ⁻¹ᵁ U).ι ≫ p) := by
  letI : QuasiCompact (f ≫ q) := hf.symm ▸ inferInstance
  letI : QuasiCompact f := QuasiCompact.of_comp f q
  have hc := f.isCompact_preimage hU.isCompact
  letI : CompactSpace (f ⁻¹ᵁ U).toScheme := isCompact_iff_compactSpace.mp hc
  exact ⟨inferInstance,inferInstance,inferInstance⟩

end VasiuICM
#print axioms VasiuICM.affineTargetRestriction_source_properties
