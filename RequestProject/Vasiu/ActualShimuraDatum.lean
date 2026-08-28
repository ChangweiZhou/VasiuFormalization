import RequestProject.Conditional.CorrectedHodgeCoverSourceData

/-!
# Narrow actual Shimura-datum carrier (R1B/R1C)

This carrier contains exactly one represented Shimura datum: its actual group,
its datum, and the literal Shimura/adjoint-abelian-type proofs.  Good-Hodge-cover
choices (a cover group, its derived subgroup, and Vasiu's universal isogeny
family) belong to `CorrectedGoodHodgeCoverSourceData`, not to the semantic
object represented here.  Keeping those later R1E inputs out of this carrier is
what lets an already constructed adjoint datum exist before a good cover has
been supplied.
-/

namespace VasiuICM

universe v

structure ActualShimuraDatum where
  boundary : ShimuraDatumBoundary.{v}
  group : AffineGroupHopf.{0, v} ℚ
  datum : boundary.Datum
  isShimuraPair : boundary.IsShimuraPair group datum
  isAdjointAbelianType : boundary.IsAdjointAbelianType group datum

namespace ActualShimuraDatum

/-- The reflex field is source-constructed from the actual boundary and datum. -/
abbrev reflexField (D : ActualShimuraDatum.{v}) : ReflexNumberField :=
  D.boundary.reflexField D.datum

noncomputable def ofCorrected
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {L : GoodEmbeddingBoundary.{v}}
    (C : CorrectedGoodHodgeCoverSourceData.{v} p hp S L) :
    ActualShimuraDatum.{v} where
  boundary := S
  group := C.adjointGroup
  datum := C.adjointDatum
  isShimuraPair := C.adjointIsShimuraPair
  isAdjointAbelianType := C.adjointIsAdjointAbelianType

@[simp] theorem ofCorrected_boundary
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {L : GoodEmbeddingBoundary.{v}}
    (C : CorrectedGoodHodgeCoverSourceData.{v} p hp S L) :
    (ofCorrected C).boundary = S := rfl

@[simp] theorem ofCorrected_group
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {L : GoodEmbeddingBoundary.{v}}
    (C : CorrectedGoodHodgeCoverSourceData.{v} p hp S L) :
    (ofCorrected C).group = C.adjointGroup := rfl

theorem ofCorrected_datum
    {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
    {L : GoodEmbeddingBoundary.{v}}
    (C : CorrectedGoodHodgeCoverSourceData.{v} p hp S L) :
    (ofCorrected C).datum = C.adjointDatum := rfl

abbrev toBoundary (D : ActualShimuraDatum.{v}) : ShimuraDatumBoundary.{v} :=
  D.boundary

end ActualShimuraDatum

/-! The existing represented anti-vacuity model supplies a fully typed carrier
probe.  It remains non-gating because its datum is the zero-dimensional toy
model, not the intended nontrivial Shimura datum. -/
noncomputable def trivialActualShimuraDatum : ActualShimuraDatum.{0} :=
  ActualShimuraDatum.ofCorrected RepresentedHodgeCoverModel.data

end VasiuICM
