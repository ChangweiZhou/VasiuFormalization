import RequestProject.Conditional.FiniteLevelOfICM
import RequestProject.Conditional.NormalizationAllLevelCover

/-!
# The Hodge-cover model inherits the extension property from the base model

Informal source references.

* `GST_src/ST.tex`, Cor. 8.2.3: `M₁` is the normalization of `M` in `Sh(G₁,X₁)/H_{1p}` and
  a pro-étale cover of `M`.
* `Va3_src/Va3_2003.tex`, 3.2.3.1 5): the extension property passes to normalizations.

`CorrectedPreabelianTransferData` carries two integral-canonical-model inputs,
`baseModel_isICM` and `coverModel_isICM` (audit finding N11: the production assumes the
integral-canonical-model property of both models).  But the cover is, by the data's own
fields, the normalization of the base in the generic Hodge-cover Shimura variety
(`coverNormalization_isNormalization`, `coverNormalization_over`).  So the extension-property
half of the cover input follows from the base input:

* `coverModel_extensionProperty_of_baseModel` — in the old single-object form;
* `coverModel_hasAllLevelCoverWithEP_of_baseModel` — in the corrected form of audit items
  2a/2b: an all-level object with the extension property over `M` gives one over `M₁`;
* `coverModel_isFiniteLevelOfICM_of_baseModel` — the corrected cover predicate
  (`ModelGeometryBoundary.IsFiniteLevelOfICM`) from the corrected base predicate and the
  cover's finite-level geometry (smooth, surjective, generic identification), which holds
  for real data.

The one hypothesis is that the boundary's test class is generically normal
(`NormalizationLifting.IsGenericallyNormalTestClass`): its test schemes are integrally closed
in their generic fibres.  This is proved for the smooth test class over an integrally closed
domain (`NormalizationLifting.smoothTestClass_isGenericallyNormal`), the class of the actual
modular boundary.  For Vasiu's healthy regular class it is normality of regular schemes
(Tier D).

Since iteration 4 the fields of `CorrectedPreabelianTransferData` are the corrected predicates
(`baseModel_isFiniteLevelOfICM`, `coverModel_isFiniteLevelModel`), and
`coverModel_isFiniteLevelOfICM` derives the cover's corrected predicate from them.
-/

noncomputable section

namespace VasiuICM

universe v

open AlgebraicGeometry CategoryTheory

variable {p : ℕ} {hp : p.Prime} {S : ShimuraDatumBoundary.{v}}
  {Lb : GoodEmbeddingBoundary.{v}}

namespace CorrectedPreabelianTransferData

variable {B : ModelGeometryBoundary.{v} S} (D : CorrectedPreabelianTransferData p hp S Lb B)

/-- **The cover model's extension property from the base model's** ([Va3, 3.2.3.1 5)]): the
cover is the normalization of the base in the generic Hodge-cover Shimura variety, and both
use the boundary's test class at the base prime. -/
theorem coverModel_extensionProperty_of_baseModel
    (hT : NormalizationLifting.IsGenericallyNormalTestClass
      (B.healthyRegularTestClass (S.reflexField D.hodgeCover.adjointDatum) D.basePrime))
    (hbase : ICMGeometry.HasExtensionProperty
      (B.genericShimuraVariety D.hodgeCover.adjointGroup
        D.hodgeCover.adjointFiniteAdelicLevel D.hodgeCover.adjointDatum
        (S.reflexField D.hodgeCover.adjointDatum) D.basePrime).testClass
      D.baseModel.structureMorphism) :
    ICMGeometry.HasExtensionProperty
      (B.genericShimuraVariety D.hodgeCover.coverGroup
        D.hodgeCover.coverFiniteAdelicLevel D.hodgeCover.coverDatum
        (S.reflexField D.hodgeCover.adjointDatum) D.basePrime).testClass
      D.coverModel.structureMorphism := by
  rw [B.genericShimuraVariety_testClass] at hbase ⊢
  rw [← D.coverNormalization_over]
  exact NormalizationLifting.hasExtensionProperty_of_isNormalizationOfIn hT
    D.coverGenericToBaseModel.hom D.coverNormalization_isNormalization hbase

/-- **The corrected cover clause from the corrected base clause**: an all-level object with
the extension property over the base model `M` gives one over the cover model `M₁`
(namely `M₁ ×_M 𝓜`). -/
theorem coverModel_hasAllLevelCoverWithEP_of_baseModel
    (hT : NormalizationLifting.IsGenericallyNormalTestClass
      (B.healthyRegularTestClass (S.reflexField D.hodgeCover.adjointDatum) D.basePrime))
    (hbase : ICMGeometry.HasAllLevelCoverWithEP
      (B.genericShimuraVariety D.hodgeCover.adjointGroup
        D.hodgeCover.adjointFiniteAdelicLevel D.hodgeCover.adjointDatum
        (S.reflexField D.hodgeCover.adjointDatum) D.basePrime).testClass
      D.baseModel.structureMorphism) :
    ICMGeometry.HasAllLevelCoverWithEP
      (B.genericShimuraVariety D.hodgeCover.coverGroup
        D.hodgeCover.coverFiniteAdelicLevel D.hodgeCover.coverDatum
        (S.reflexField D.hodgeCover.adjointDatum) D.basePrime).testClass
      D.coverModel.structureMorphism := by
  rw [B.genericShimuraVariety_testClass] at hbase ⊢
  exact NormalizationLifting.hasAllLevelCoverWithEP_of_isNormalizationOfIn hT
    D.coverGenericToBaseModel.hom D.coverNormalization_isNormalization
    D.coverNormalization_over hbase

/-- **The corrected cover predicate from the corrected base predicate** and the cover's
finite-level geometry.  This is the replacement for the input `coverModel_isICM`: its
extension-property content is a theorem of the base clause. -/
theorem coverModel_isFiniteLevelOfICM_of_baseModel
    (hT : NormalizationLifting.IsGenericallyNormalTestClass
      (B.healthyRegularTestClass (S.reflexField D.hodgeCover.adjointDatum) D.basePrime))
    (hcover : B.IsFiniteLevelModel D.hodgeCover.coverGroup
      D.hodgeCover.coverFiniteAdelicLevel D.hodgeCover.coverDatum
      (S.reflexField D.hodgeCover.adjointDatum) D.basePrime D.coverModel)
    (hbase : B.IsFiniteLevelOfICM D.hodgeCover.adjointGroup
      D.hodgeCover.adjointFiniteAdelicLevel D.hodgeCover.adjointDatum
      (S.reflexField D.hodgeCover.adjointDatum) D.basePrime D.baseModel) :
    B.IsFiniteLevelOfICM D.hodgeCover.coverGroup
      D.hodgeCover.coverFiniteAdelicLevel D.hodgeCover.coverDatum
      (S.reflexField D.hodgeCover.adjointDatum) D.basePrime D.coverModel :=
  ⟨hcover, D.coverModel_hasAllLevelCoverWithEP_of_baseModel hT hbase.2⟩

/-- **The cover is the finite level of an integral canonical model**, from the data's own
fields (iteration 4): its finite-level geometry is the field `coverModel_isFiniteLevelModel`,
and its all-level extension property is transported from the base's corrected field. -/
theorem coverModel_isFiniteLevelOfICM
    (hT : NormalizationLifting.IsGenericallyNormalTestClass
      (B.healthyRegularTestClass (S.reflexField D.hodgeCover.adjointDatum) D.basePrime)) :
    B.IsFiniteLevelOfICM D.hodgeCover.coverGroup
      D.hodgeCover.coverFiniteAdelicLevel D.hodgeCover.coverDatum
      (S.reflexField D.hodgeCover.adjointDatum) D.basePrime D.coverModel :=
  D.coverModel_isFiniteLevelOfICM_of_baseModel hT D.coverModel_isFiniteLevelModel
    D.baseModel_isFiniteLevelOfICM

/-- Given the old finite-level extension property of the base (`BaseFiniteLevelEP`, no longer
part of the data), the cover's old finite-level extension property follows. -/
theorem coverModel_extensionProperty_eq_derived
    (hT : NormalizationLifting.IsGenericallyNormalTestClass
      (B.healthyRegularTestClass (S.reflexField D.hodgeCover.adjointDatum) D.basePrime))
    (hEP : D.BaseFiniteLevelEP) :
    ICMGeometry.HasExtensionProperty
      (B.genericShimuraVariety D.hodgeCover.coverGroup
        D.hodgeCover.coverFiniteAdelicLevel D.hodgeCover.coverDatum
        (S.reflexField D.hodgeCover.adjointDatum) D.basePrime).testClass
      D.coverModel.structureMorphism :=
  D.coverModel_extensionProperty_of_baseModel hT (D.baseModel_extensionProperty hEP)

end CorrectedPreabelianTransferData

end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.CorrectedPreabelianTransferData.coverModel_hasAllLevelCoverWithEP_of_baseModel
#print axioms
  VasiuICM.CorrectedPreabelianTransferData.coverModel_isFiniteLevelOfICM_of_baseModel
