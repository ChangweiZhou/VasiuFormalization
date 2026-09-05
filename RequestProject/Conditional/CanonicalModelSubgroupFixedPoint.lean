import RequestProject.Conditional.CorrectedPreabelianTransferSourceData

/-!
# Embedded subgroup fixed points of the indexed Hodge domain

This is only a subgroup fixed-point construction. It is not a special pair:
it asserts neither a torus splitting nor a represented Hodge factorization.
No reciprocity certificate is defined here.
-/
namespace VasiuICM
universe v
variable {S : ShimuraDatumBoundary.{v}}

/-- A source-faithful represented special pair for an actual Hodge morphism.

The rational subgroup is an actual closed subgroup of `G`; being a torus is
certified by an actual split-torus bialgebra isomorphism after base change to
`ℂ`; and the Hodge morphism factors through the actual real base change of
that same closed subgroup.  In particular, subgroup fixedness alone cannot
inhabit this structure. -/
structure RepresentedSpecialPair
    (G : AffineGroupHopf.{0, v} ℚ)
    (D : AffineGroupHopf.{0, v} ℝ)
    (h : AffineGroupHopf.Hom D (G.baseChange ℝ)) where
  closedSubgroup : G.ClosedSubgroup
  rank : ℕ
  complexSplitting :
    ((closedSubgroup.toAffineGroup).baseChange ℂ).Coord ≃ₐc[ℂ]
      (splitTorus ℂ rank).Coord
  hodgeFactor :
    AffineGroupHopf.Hom D (closedSubgroup.baseChange ℝ).toAffineGroup
  hodgeFactorization :
    AffineGroupHopf.Hom.comp (closedSubgroup.baseChange ℝ).inclusion
      hodgeFactor = h

/-- An embedded rational subgroup fixing a Hodge-domain point. -/
structure CanonicalModelSubgroupFixedPoint (I : CanonicalModelComplexIndex S) where
  subgroup : AffineGroupHopf.{0, v} ℚ
  embedding : AffineGroupHopf.Hom subgroup I.group
  embedding_points_injective : ∀ (A : Type v) [CommRing A] [Algebra ℚ A],
    Function.Injective (AffineGroupHopf.Hom.pointsMap (A := A) embedding)
  hodgePoint : I.hodgeDomain.carrier
  hodgePoint_fixed : ∀ t : subgroup.Points ℚ,
    (AffineGroupHopf.Hom.pointsMap (A := ℚ) embedding t) • hodgePoint = hodgePoint

noncomputable def CanonicalModelSubgroupFixedPoint.quotientPoint
    {I : CanonicalModelComplexIndex S} (P : CanonicalModelSubgroupFixedPoint I)
    (a : I.group.Points RationalFiniteAdeleRing) :
    AdelicDoubleQuotient I.group I.hodgeDomain I.level :=
  Quotient.mk _ (P.hodgePoint, a)

/-- Rational subgroup translation is absorbed by the left rational quotient. -/
theorem CanonicalModelSubgroupFixedPoint.quotientPoint_rational_subgroup
    {I : CanonicalModelComplexIndex S} (P : CanonicalModelSubgroupFixedPoint I)
    (t : P.subgroup.Points ℚ) (a : I.group.Points RationalFiniteAdeleRing) :
    P.quotientPoint a =
      P.quotientPoint
        (rationalPointToFiniteAdele I.group
          (AffineGroupHopf.Hom.pointsMap P.embedding t) * a) := by
  apply Quotient.sound
  refine ⟨AffineGroupHopf.Hom.pointsMap P.embedding t, 1, ?_, ?_⟩
  · exact (P.hodgePoint_fixed t).symm
  · simp

end VasiuICM
