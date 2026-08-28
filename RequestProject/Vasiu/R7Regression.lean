import RequestProject.Vasiu.TargetMAE3Attachment

/-!
# R7 Target-M endpoint regression

The endpoint is checked through the actual Target-M input and the already
constructed AE.3 attachment.  No target conclusion is accepted as a field of
the actual input: it is derived through the spine's transfer theorem.
-/

namespace VasiuICM

universe v

theorem conditional_actual_target_m_spine_derives_conclusion_and_prime_bound
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}}
    {E : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} D.toBoundary}
    (I : ActualTargetMSpineInput p hp D E B) :
    TargetMConclusion I.toSpineInput ∧ 5 ≤ p :=
  ⟨conditionalActualTargetMSpine I,
    conditionalActualTargetMSpine_five_le I⟩

theorem honest_m1_witness_derives_conclusion_and_prime_bound
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}}
    {E : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} D.toBoundary}
    (W : HonestM1Witness p hp D E B) :
    TargetMConclusion W.input.toSpineInput ∧ 5 ≤ p :=
  ⟨actualTargetMSpine W, actualTargetMSpine_five_le W⟩

theorem ae3_attachment_keeps_target_m_spine_conclusion
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}}
    {E : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} D.toBoundary}
    {I : ActualTargetMSpineInput p hp D E B}
    (A : TargetMAE3Attachment I) :
    TargetMConclusion I.toSpineInput ∧
      AffineGroupHopf.IsReductive A.representedIntegralGroup :=
  A.conditionalTargetMSpine_with_ae3

theorem actual_target_m_spine_input_keeps_hodge_group_consistency
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}}
    {E : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} D.toBoundary}
    (I : ActualTargetMSpineInput p hp D E B) :
    I.data.hodgeCover.adjointGroup = D.group :=
  I.data_hodge_group_eq

theorem actual_target_m_spine_input_keeps_residual_boundary_consistency
    {p : ℕ} {hp : p.Prime}
    {D : ActualShimuraDatum.{v}}
    {E : GoodEmbeddingBoundary.{v}} {B : ModelGeometryBoundary.{v} D.toBoundary}
    (I : ActualTargetMSpineInput p hp D E B) :
    I.residualBoundary.shimuraDatum = D.toBoundary ∧
      I.residualBoundary.embeddingBoundary = E :=
  ⟨I.residualBoundary_shimuraDatum, I.residualBoundary_embeddingBoundary⟩

end VasiuICM
