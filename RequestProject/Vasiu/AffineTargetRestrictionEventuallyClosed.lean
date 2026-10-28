import RequestProject.Vasiu.AffineTargetRestrictionProperties
import RequestProject.Vasiu.AffineCoefficientRestrictionCartesian

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
namespace VasiuICM
variable {D R : Type u} [CommRing D] [CommRing R] [Algebra D R]
  {X Y : Scheme.{u}} (p : X ⟶ Spec (.of D)) (q : Y ⟶ Spec (.of D))
  (f : X ⟶ Y) (hf : f ≫ q = p)

theorem affineTargetRestriction_eventually_closedImmersion
    [QuasiCompact p] [QuasiSeparated p] [LocallyOfFinitePresentation p]
    [QuasiSeparated q]
    [IsClosedImmersion (affineCoefficientBaseChangeMap p q f hf R)]
    (U : Y.Opens) (hU : IsAffineOpen U) :
    ∃ E : Subalgebra D R, E.FG ∧ IsClosedImmersion
      (affineCoefficientBaseChangeMap ((f ⁻¹ᵁ U).ι ≫ p) (U.ι ≫ q)
        (f ∣_ U) (coefficientRestriction_over p q f hf U) E) := by
  obtain ⟨hc,hqs,hfp⟩ := affineTargetRestriction_source_properties p q f hf U hU
  letI := hc
  letI := hqs
  letI := hfp
  letI : IsAffine U.toScheme := hU
  letI : IsClosedImmersion
      (affineCoefficientBaseChangeMap ((f ⁻¹ᵁ U).ι ≫ p) (U.ι ≫ q)
        (f ∣_ U) (coefficientRestriction_over p q f hf U) R) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      (affineCoefficientRestriction_isPullback p q f hf U R).flip inferInstance
  exact affineTargetMap_eventually_closedImmersion
    ((f ⁻¹ᵁ U).ι ≫ p) (U.ι ≫ q) (f ∣_ U) (coefficientRestriction_over p q f hf U)

end VasiuICM
#print axioms VasiuICM.affineTargetRestriction_eventually_closedImmersion
