import RequestProject.Vasiu.StandardModularActualGenericBoundary
import RequestProject.Conditional.TransferCoverFromBase

/-!
# At the actual modular boundary the cover's corrected clause follows from the base's

Informal source references: `Va3_src/Va3_2003.tex`, 3.2.3.1 5); `GST_src/ST.tex`, Cor. 8.2.3.

The actual modular boundary uses the smooth test class over the local ring `O_(w)` of every
reflex prime `w`.  That ring is an integrally closed domain (a localization of a ring of
integers), so its smooth schemes are integrally closed in their generic fibres
(`NormalizationLifting.smoothTestClass_isGenericallyNormal`).  Hence, for every transfer datum
over this boundary, the corrected cover clause (`ModelGeometryBoundary.IsFiniteLevelOfICM` for
`M₁`) follows from the corrected base clause and the cover's finite-level geometry, with no
further hypothesis (`transferData_coverModel_isFiniteLevelOfICM`).
-/

noncomputable section

namespace VasiuICM
namespace StandardModularActualGenericBoundary

open CategoryTheory AlgebraicGeometry
open ModularCurveLiteralSemantics

variable {p : ℕ} {hp : p.Prime} (P : StandardModularExactGenericPackage.ModularGenericPackage p hp)

/-- **The test class of the actual modular boundary is generically normal**, at every reflex
prime: it is the smooth test class over an integrally closed domain. -/
theorem actualModularBoundary_isGenericallyNormal (E : ReflexNumberField)
    (w : ReflexPrimeDatum E) :
    NormalizationLifting.IsGenericallyNormalTestClass
      ((actualModularBoundary P).healthyRegularTestClass E w) :=
  NormalizationLifting.smoothTestClass_isGenericallyNormal

/-- **The corrected cover clause from the corrected base clause, at the actual modular
boundary.**  For any transfer datum over the actual modular boundary, the Hodge-cover model is
the finite level of an integral canonical model as soon as the base model is and the cover has
its finite-level geometry.  No extension property of a finite level enters. -/
theorem transferData_coverModel_isFiniteLevelOfICM {Lb : GoodEmbeddingBoundary.{0}}
    (D : CorrectedPreabelianTransferData p hp boundary Lb (actualModularBoundary P))
    (hcover : (actualModularBoundary P).IsFiniteLevelModel D.hodgeCover.coverGroup
      D.hodgeCover.coverFiniteAdelicLevel D.hodgeCover.coverDatum
      (boundary.reflexField D.hodgeCover.adjointDatum) D.basePrime D.coverModel)
    (hbase : (actualModularBoundary P).IsFiniteLevelOfICM D.hodgeCover.adjointGroup
      D.hodgeCover.adjointFiniteAdelicLevel D.hodgeCover.adjointDatum
      (boundary.reflexField D.hodgeCover.adjointDatum) D.basePrime D.baseModel) :
    (actualModularBoundary P).IsFiniteLevelOfICM D.hodgeCover.coverGroup
      D.hodgeCover.coverFiniteAdelicLevel D.hodgeCover.coverDatum
      (boundary.reflexField D.hodgeCover.adjointDatum) D.basePrime D.coverModel :=
  D.coverModel_isFiniteLevelOfICM_of_baseModel
    (actualModularBoundary_isGenericallyNormal P _ _) hcover hbase

end StandardModularActualGenericBoundary
end VasiuICM

/-! ## Soundness check -/

#print axioms
  VasiuICM.StandardModularActualGenericBoundary.transferData_coverModel_isFiniteLevelOfICM
