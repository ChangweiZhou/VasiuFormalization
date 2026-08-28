import RequestProject.Vasiu.ActualShimuraDatum
import RequestProject.Vasiu.ActualHodgeSiegelCarrier
import RequestProject.Vasiu.TargetMAE3Attachment
import RequestProject.Vasiu.TargetMAE3RepresentedBridge
import RequestProject.Vasiu.ActualHodgeMethodI

/-!
# R1A regression fixture

This file is intentionally small.  It checks the integration seam that R1A
owns without treating the zero-dimensional represented model as the intended
Shimura example.  The actual datum carrier deliberately stops before the later
good-cover and derived-isogeny inputs.
-/

namespace VasiuICM

open CategoryTheory AlgebraicGeometry

universe v

namespace ActualShimuraDatum

theorem ofCorrected_reflexField_is_source_value
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {L : GoodEmbeddingBoundary.{v}}
    (C : CorrectedGoodHodgeCoverSourceData.{v} p hp S L) :
    (ofCorrected C).reflexField = S.reflexField C.adjointDatum :=
  rfl

theorem trivial_probe_is_explicitly_zero_dimensional :
    trivialActualShimuraDatum.datum = PUnit.unit := rfl

theorem actual_cover_projection_keeps_the_cover_group
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {D : ActualShimuraDatum.{v}} {L : GoodEmbeddingBoundary.{v}}
    (C : ActualCorrectedHodgeCover p hp S D L) :
    (ActualHodgeSiegelCarrier.ofActualCover C).group = C.source.coverGroup := rfl

theorem actual_cover_projection_keeps_lattice_and_embedding_certificates
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {D : ActualShimuraDatum.{v}} {L : GoodEmbeddingBoundary.{v}}
    (C : ActualCorrectedHodgeCover p hp S D L) :
    (ActualHodgeSiegelCarrier.ofActualCover C).lattice =
        C.source.goodLatticeContext ∧
      (ActualHodgeSiegelCarrier.ofActualCover C).goodLattice =
        C.source.goodLatticeAtP ∧
      (ActualHodgeSiegelCarrier.ofActualCover C).goodEmbedding =
        C.source.goodEmbeddingAtP :=
  ⟨rfl, rfl, rfl⟩

theorem exact_attachment_keeps_integral_model
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}} {L : GoodEmbeddingBoundary.{v}}
    {B : ModelGeometryBoundary.{v} D.toBoundary}
    (I : ActualTargetMSpineInput p hp D L B) :
    (TargetMAE3Attachment.ofExactIntegralModel (I := I)).representedIntegralGroup =
      I.data.hodgeCover.coverIntegralModel.model := rfl

theorem identity_weil_restriction_supports_multiplicative_group :
    (ActualWeilRestrictionCarrier.ofIdentity
      (AffineGroupHopf.multiplicativeGroup ℚ)).sourceGroup =
      AffineGroupHopf.multiplicativeGroup ℚ := rfl

theorem split_tensor_coefficient_fst_is_actual_projection
    (B : Type) [CommRing B] [Algebra ℚ B] (b : B) :
    (ActualWeilRestrictionCarrier.splitTensorEquiv B
      ((1, 0) ⊗ₜ[ℚ] b)).1 = b := by
  simp

theorem weil_restriction_witness_projection_preserves_groups
    {A : Type} [CommRing A] [Algebra ℚ A] [Module.Finite ℚ A]
    (H : AffineGroupHopf.{0, v} A) (RH : AffineGroupHopf.{0, v} ℚ)
    (W : IsWeilRestrictionOf A H RH) :
    (ActualWeilRestrictionCarrier.ofWitness H RH W).baseGroup = RH ∧
      (ActualWeilRestrictionCarrier.ofWitness H RH W).sourceGroup = H :=
  ⟨rfl, rfl⟩

theorem represented_equalizer_model_reductivity_constructor_keeps_group
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}}
    {E : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} D.toBoundary}
    {I : ActualTargetMSpineInput p hp D E B}
    (X : IntegralRepresentedAE3Pilot.{v} p hp)
    (Q : X.pilot.EqualizerHopfDescent)
    (comparison : AffineGroupHopf.Hom (X.descendedGroup Q)
      I.data.hodgeCover.coverIntegralModel.model)
    (comparison_isIso : comparison.IsIsomorphism) :
    (TargetMAE3Attachment.ofRepresentedEqualizer_of_modelReductive
      X Q comparison comparison_isIso).representedIntegralGroup = X.descendedGroup Q := rfl

theorem actual_hodge_method_carrier_exposes_messing_module
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}}
    {E : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} D.toBoundary}
    {I : ActualTargetMSpineInput p hp D E B}
    (H : ActualHodgeMethodICarrier I) :
    Nonempty (Module I.data.basePrime.localRing H.dMessing) :=
  ⟨inferInstance⟩

theorem actual_hodge_method_carrier_reuses_universal_vector_extension_boundary
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}}
    {E : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} D.toBoundary}
    {I : ActualTargetMSpineInput p hp D E B}
    (H : ActualHodgeMethodICarrier I) :
    IsVectorGroupLocally
      (Va3.Dieudonne.Messing.universalVectorKernel H.abelianScheme
        H.universalVectorExtensionExists) :=
  H.universalVectorKernel_is_vectorGroup

theorem actual_hodge_method_carrier_identifies_abelian_messing_carriers
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}}
    {E : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} D.toBoundary}
    {I : ActualTargetMSpineInput p hp D E B}
    (H : ActualHodgeMethodICarrier I) :
    Nonempty
      (H.dMessing ≃ₗ[I.data.basePrime.localRing]
        Va3.Dieudonne.Messing.dMessingAbelianUVE H.abelianScheme
          H.universalVectorExtensionExists) :=
  H.dMessing_identifies_with_abelianUVE_carrier

theorem actual_hodge_method_carrier_keeps_universal_messing_extension
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}}
    {E : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} D.toBoundary}
    {I : ActualTargetMSpineInput p hp D E B}
    (H : ActualHodgeMethodICarrier I) :
    Va3.Dieudonne.Messing.IsUniversalMessingVectorExtension H.messingExtension :=
  H.messingExtension_is_universal

theorem actual_hodge_method_carrier_dMessing_is_invariant
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}}
    {E : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} D.toBoundary}
    {I : ActualTargetMSpineInput p hp D E B}
    (H : ActualHodgeMethodICarrier I)
    (Y : Va3.Dieudonne.Messing.MessingVectorExtension
      H.abelianScheme.toCommGroupSchemeOver)
    (hY : Va3.Dieudonne.Messing.IsUniversalMessingVectorExtension Y) :
    Nonempty
      (Va3.Dieudonne.Messing.dMessing H.messingExtension ≃ₗ[
        I.data.basePrime.localRing] Va3.Dieudonne.Messing.dMessing Y) :=
  H.dMessing_invariant_under_universal_extension Y hY

theorem actual_hodge_method_carrier_exposes_actual_p_divisible_tower
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}}
    {E : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} D.toBoundary}
    {I : ActualTargetMSpineInput p hp D E B}
    (H : ActualHodgeMethodICarrier I) (n : ℕ) :
    H.pDivisibleGroup.stage n = H.abelianScheme.torsion (p ^ n) :=
  H.pDivisibleGroup_stage n

theorem actual_hodge_method_carrier_base_change_exposes_stage_iso
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}}
    {E : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} D.toBoundary}
    {I : ActualTargetMSpineInput p hp D E B}
    (H : ActualHodgeMethodICarrier I)
    {T : Scheme}
    (g : T ⟶ Spec (CommRingCat.of I.data.basePrime.localRing))
    (n : ℕ) :
    Nonempty (((H.baseChangedPDivisibleGroup g).stage n).carrier ≅
      Limits.pullback ((H.pDivisibleGroup.stage n).hom) g) :=
  ⟨H.baseChangedPDivisibleGroup_stageIso g n⟩

end ActualShimuraDatum

end VasiuICM
