import RequestProject.Vasiu.WeierstrassCubicIntrinsicFieldTorsion
import RequestProject.Crystalline.FiniteEtaleSchemeGeometricCardinality

/-! # Rank of the literal intrinsic torsion coordinate algebra over a field

The rank conclusion uses the actual scheme kernel and its own global
sections. Finite étaleness is explicit here; the universal geometric-fibre
specialization supplies it through the existing multiplication theorem.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory NeronModelInfra

namespace VasiuICM.WeierstrassCubic

variable {K : Type u} [Field K] [DecidableEq K] [IsAlgClosed K]
  (W : WeierstrassCurve K) [W.IsElliptic]

theorem intrinsicFieldTorsionCoordinateRank (n : ℕ) (hn : (n : K) ≠ 0)
    [IsFinite ((projectiveCommGroupScheme W).torsion n).hom]
    [Etale ((projectiveCommGroupScheme W).torsion n).hom] :
    Module.finrank K
      (finiteSchemeCoordinateRing ((projectiveCommGroupScheme W).torsion n).hom) = n ^ 2 := by
  rw [finiteEtaleScheme_finrank_eq_card_sections]
  exact intrinsicFieldTorsionSection_card W n hn

end VasiuICM.WeierstrassCubic
