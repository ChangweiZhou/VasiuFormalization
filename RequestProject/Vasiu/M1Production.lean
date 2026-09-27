import RequestProject.Vasiu.ModularCurveLiteralSemantics
import RequestProject.Vasiu.StandardModularCoverNormalizationTrivial
import RequestProject.Vasiu.ModularCurveCMReciprocity
import RequestProject.Vasiu.ModularCurveToricTarget
import RequestProject.Vasiu.StandardModularGroupModels
import RequestProject.Vasiu.StandardModularIntegralModels
import RequestProject.Vasiu.StandardModularPAdicLevel
import RequestProject.Vasiu.StandardModularFixedPAdicCompatibility
import RequestProject.Vasiu.StandardModularFiniteAdeleLevel
import RequestProject.Vasiu.StandardModularPointTopology
import RequestProject.Vasiu.StandardModularGL2FiniteAdeleLevel
import RequestProject.Vasiu.StandardModularToricTargetFiniteAdeleLevel
import RequestProject.Vasiu.StandardModularAdjointLevels
import RequestProject.Vasiu.StandardModularGL2PAdicCompactness
import RequestProject.Vasiu.StandardModularToricTargetPAdicCompactness
import RequestProject.Vasiu.StandardModularGL2FiniteAdeleCompactness
import RequestProject.Vasiu.StandardModularToricTargetFiniteAdeleCompactness
import RequestProject.Vasiu.StandardModularGL2AwayFromPCompactness
import RequestProject.Vasiu.StandardModularToricTargetAwayFromPCompactness
import RequestProject.Vasiu.StandardModularM1Nondegeneracy
import RequestProject.Vasiu.GL2AdjointFppfSurjective
import RequestProject.Vasiu.StandardModularGoodEmbedding
import RequestProject.Vasiu.StandardModularIntegralA1
import RequestProject.Vasiu.StandardModularIntegralA1Presentation
import RequestProject.Vasiu.StandardModularIntegralA1RootDatum
import RequestProject.Vasiu.StandardModularIntegralA1WeylAction
import RequestProject.Vasiu.StandardModularIntegralGL2BigCell
import RequestProject.Vasiu.StandardModularIntegralGL2BruhatCover
import RequestProject.Vasiu.StandardModularIntegralGL2BruhatSecondChart
import RequestProject.Vasiu.StandardModularPGL2FppfSurjective
import RequestProject.Vasiu.StandardModularPGL2ConnectedFibres
import RequestProject.Vasiu.StandardModularPGL2Smoothness
import RequestProject.Vasiu.StandardModularPGL2GeometricReductivity
import RequestProject.Vasiu.StandardModularUnramifiedHyperspecial
import RequestProject.Vasiu.StandardModularToricTargetGeometry
import RequestProject.Vasiu.StandardModularFullLevelComplexReduction
import RequestProject.Vasiu.StandardModularRationalHodgeStabilizer
import RequestProject.Vasiu.StandardModularHodgePeriod
import RequestProject.Vasiu.StandardModularPeriodCoordinate
import RequestProject.Vasiu.StandardModularEllipticLattice
import RequestProject.Vasiu.StandardModularEllipticLatticeModuli
import RequestProject.Vasiu.StandardModularPeriodLatticeQuotient
import RequestProject.Vasiu.StandardModularPeriodWeierstrass
import RequestProject.Vasiu.StandardModularVa3ReflexGaloisBase
import RequestProject.Vasiu.StandardModularVa3GeometricBase
import RequestProject.Vasiu.StandardModularCoverNormalization
import RequestProject.Vasiu.StandardModularVa3SourceFields
import RequestProject.Vasiu.StandardModularFixedModelBoundary
import RequestProject.Vasiu.StandardModularVa3K0ComponentConnectedness
import RequestProject.Conditional.Va3ComponentGeometricConnectedness
import RequestProject.Vasiu.StandardModularLevelThreeComponentTower
import RequestProject.Vasiu.StandardModularVa3SourceExtensionData

/-!
# M1 production root

This is the only module permitted to claim progress toward an honest M1
instance. It roots the actual modular objects and assembles the twelve proved
anti-vacuity clauses at their exact dependent indices. It does not construct
the Va3 source package, a nonconstant tower, or nontrivial transfer, and hence
does not declare an unconditional M1 theorem.

Adding an import here is not enough to retire a dependency. A future
declaration must use the imported mathematics to remove a named input from the
forward constructor ending at `actualTargetMSpine`.
-/

namespace VasiuICM
namespace M1Production

/-- The represented rational group of the current modular witness. -/
noncomputable abbrev modularGroup := ModularCurveShimura.rationalGroup

/-! The represented base-change compatibility theorems below use the actual
Hopf structures on the integral and field-valued `GL₂` coordinate algebras.
These local instances expose those structures to this production module; they
do not add a premise or alter any source-facing carrier. -/
noncomputable local instance modularIntegralGL2Hopf (p : ℕ) (hp : p.Prime) :
    HopfAlgebra (IntLocalizedAt p hp)
      (GeneralLinearCoordinate.Coordinate (Fin 2) (IntLocalizedAt p hp)) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) (IntLocalizedAt p hp)

noncomputable local instance modularFieldGL2Hopf (K : Type) [Field K] :
    HopfAlgebra K (GeneralLinearCoordinate.Coordinate (Fin 2) K) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) K

/-! The exact field-valued represented closure now has an object-level
source-faithful rank-one certificate.  This is a concrete producer for the
split-presentation obligation; the independent reductivity theorem below
remains a separate, unresolved source interface. -/
noncomputable def modularClosureSourceFaithfulRankOneData
    (p : ℕ) (hp : p.Prime)
    (K : Type) [Field K] [Algebra (IntLocalizedAt p hp) K] :
    letI : Algebra (StandardModularZariskiClosure.input p hp).R K := by
      change Algebra (IntLocalizedAt p hp) K
      infer_instance
    SourceFaithfulSplitRankOne.Data
      ((StandardModularZariskiClosure.closureData p hp).closureGroup.baseChange K) :=
  by
    letI : Algebra (StandardModularZariskiClosure.input p hp).R K := by
      change Algebra (IntLocalizedAt p hp) K
      infer_instance
    exact StandardModularReductivity.exactData p hp K

/-! The complete source-faithful rank-one criterion is exposed at the same
exact represented determinant-one fibre.  This closes the presentation work
of Gate 3A; it is intentionally not coerced into Gate 3B's reductivity
premise. -/
noncomputable def modularClosureSourceFaithfulSplitRankOneCriterion
    (p : ℕ) (hp : p.Prime)
    (K : Type) [Field K] [Algebra (IntLocalizedAt p hp) K] :
    letI : Algebra (StandardModularZariskiClosure.input p hp).R K := by
      change Algebra (IntLocalizedAt p hp) K
      infer_instance
    SourceFaithfulSplitRankOne.Criterion
      (StandardModularZariskiClosure.closureFibreSpecialLinear p hp K).toAffineGroup :=
  by
    letI : Algebra (StandardModularZariskiClosure.input p hp).R K := by
      change Algebra (IntLocalizedAt p hp) K
      infer_instance
    exact StandardModularReductivity.exactRankOneCriterion p hp K

/-- The M1 cover group is the literal standard represented `GL_2`, certified
by an actual coordinate Hopf-algebra isomorphism rather than by the defective
weighted-root-generation predicate.  This does not yet certify the adjoint
group or replace the integral-model carrier. -/
noncomputable def modularGroupStandardModel :
    StandardModularModelIdentification modularGroup :=
  StandardModularModelIdentification.generalLinearTwo ℚ

/-- The exact integral `GL₂/ℤ_(p)` model identified with the represented
modular closure carries an honest rank-one root/coroot datum.  The datum is
used only as a prerequisite for the still-missing SGA 3 reductivity bridge;
this declaration does not coerce it into the legacy reductivity predicate. -/
noncomputable def modularCoverIntegralA1Datum (p : ℕ) (hp : p.Prime) :
    StandardModularIntegralA1.Datum (IntLocalizedAt p hp) :=
  StandardModularIntegralA1.standardDatum (IntLocalizedAt p hp)

/-! The same exact model also carries the ambient torus, opposite roots,
closedness, weights, and generation statements needed by the integral
source-facing presentation.  This is consumed as a prerequisite only; the
live reductivity premise below is intentionally unchanged. -/
noncomputable def modularCoverIntegralA1Presentation (p : ℕ) (hp : p.Prime) :
    StandardModularIntegralA1Presentation.Presentation (IntLocalizedAt p hp) :=
  StandardModularIntegralA1Presentation.standard (IntLocalizedAt p hp)

theorem modularCoverIntegralA1Presentation_rankOne (p : ℕ) (hp : p.Prime) :
    (modularCoverIntegralA1Presentation p hp).rankOne =
      modularCoverIntegralA1Datum p hp := by
  rfl

/-- The exact integral big cell of the production `GL₂/ℤ_(p)` model.  Its
coordinate algebra is the principal open at the upper-left matrix entry, and
the equivalence is induced by the represented multiplication morphism
`U⁻ × T² × U⁺ → GL₂`.  This closes the big-cell prerequisite without claiming
the still-missing independent reductivity bridge. -/
noncomputable def modularCoverIntegralA1BigCellAlgEquiv
    (p : ℕ) (hp : p.Prime) :
    StandardModularIntegralGL2BigCell.L (IntLocalizedAt p hp) ≃ₐ[
      IntLocalizedAt p hp]
      StandardModularIntegralGL2BigCell.BC (IntLocalizedAt p hp) :=
  StandardModularIntegralGL2BigCell.bigCellAlgEquiv (IntLocalizedAt p hp)

/-- On the unlocalized coordinate algebra, the production big-cell
equivalence is literally the existing represented big-cell pullback. -/
@[simp] theorem modularCoverIntegralA1BigCellAlgEquiv_algebraMap
    (p : ℕ) (hp : p.Prime)
    (x : GeneralLinearCoordinate.Coordinate
      (Fin 2) (IntLocalizedAt p hp)) :
    modularCoverIntegralA1BigCellAlgEquiv p hp
        (algebraMap
          (GeneralLinearCoordinate.Coordinate (Fin 2) (IntLocalizedAt p hp))
          (Localization.Away
            (GeneralLinearCoordinate.entry (Fin 2) (IntLocalizedAt p hp) 0 0)) x) =
      GL2SplitReductive.bigCellPullback (R := IntLocalizedAt p hp) x := by
  exact StandardModularIntegralGL2BigCell.bigCellAlgEquiv_algebraMap
    (IntLocalizedAt p hp) x

/-- The principal opens at the upper-left and lower-left matrix coordinates
cover the exact production `GL₂/Z_(p)` model.  This is the global
Bruhat-cover input complementing the first big-cell equivalence; it does not
itself assert reductivity. -/
theorem modularCoverIntegralA1BruhatCover_span_eq_top
    (p : ℕ) (hp : p.Prime) :
    Ideal.span
        ({StandardModularIntegralGL2BigCell.upperLeft
            (IntLocalizedAt p hp),
          GeneralLinearCoordinate.entry (Fin 2) (IntLocalizedAt p hp) 1 0} :
          Set (GeneralLinearCoordinate.Coordinate
            (Fin 2) (IntLocalizedAt p hp))) = ⊤ := by
  exact
    StandardModularIntegralGL2BruhatCover.upperLeft_lowerLeft_span_eq_top
      (IntLocalizedAt p hp)

/-- The actual root-built Weyl translation on the production integral
`GL₂/Z_(p)` coordinate algebra.  It identifies the upper-left coordinate
of the checked first big cell with the lower-left coordinate defining the
second Bruhat chart. -/
noncomputable def modularCoverIntegralA1WeylLeftTranslationEquiv
    (p : ℕ) (hp : p.Prime) :
    GeneralLinearCoordinate.Coordinate (Fin 2) (IntLocalizedAt p hp) ≃ₐ[
      IntLocalizedAt p hp]
      GeneralLinearCoordinate.Coordinate (Fin 2) (IntLocalizedAt p hp) :=
  StandardModularIntegralGL2BruhatSecondChart.weylLeftTranslationEquiv
    (IntLocalizedAt p hp)

/-- At the exact production base, the Weyl translation sends `a` exactly to
`c`. -/
theorem modularCoverIntegralA1WeylLeftTranslationEquiv_upperLeft
    (p : ℕ) (hp : p.Prime) :
    modularCoverIntegralA1WeylLeftTranslationEquiv p hp
        (StandardModularIntegralGL2BigCell.upperLeft
          (IntLocalizedAt p hp)) =
      GeneralLinearCoordinate.entry (Fin 2) (IntLocalizedAt p hp) 1 0 := by
  exact
    StandardModularIntegralGL2BruhatSecondChart.weylLeftTranslationEquiv_upperLeft
      (IntLocalizedAt p hp)

/-- The second integral big-cell chart at the exact production model.  This
is the existing `D(a)` chart transported to `D(c)` by the actual root-built
Weyl translation. -/
noncomputable def modularCoverIntegralA1SecondBigCellAlgEquiv
    (p : ℕ) (hp : p.Prime) :
    Localization.Away
        (GeneralLinearCoordinate.entry (Fin 2) (IntLocalizedAt p hp) 1 0) ≃ₐ[
      IntLocalizedAt p hp]
      StandardModularIntegralGL2BigCell.BC (IntLocalizedAt p hp) :=
  StandardModularIntegralGL2BruhatSecondChart.secondBigCellAlgEquiv
    (IntLocalizedAt p hp)

/-- On the exact production coordinate algebra, the second chart pullback is
the checked first big-cell pullback precomposed with inverse actual Weyl
translation. -/
@[simp] theorem modularCoverIntegralA1SecondBigCellAlgEquiv_algebraMap
    (p : ℕ) (hp : p.Prime)
    (x : GeneralLinearCoordinate.Coordinate
      (Fin 2) (IntLocalizedAt p hp)) :
    modularCoverIntegralA1SecondBigCellAlgEquiv p hp
        (algebraMap
          (GeneralLinearCoordinate.Coordinate
            (Fin 2) (IntLocalizedAt p hp))
          (Localization.Away
            (GeneralLinearCoordinate.entry
              (Fin 2) (IntLocalizedAt p hp) 1 0)) x) =
      GL2SplitReductive.bigCellPullback (R := IntLocalizedAt p hp)
        ((modularCoverIntegralA1WeylLeftTranslationEquiv p hp).symm x) := by
  exact
    StandardModularIntegralGL2BruhatSecondChart.secondBigCellAlgEquiv_algebraMap
      (IntLocalizedAt p hp) x

/-! The complementary principal chart of the actual represented integral
`GL₂ → PGL₂` quotient has an explicit normalized matrix and displayed
inverse. -/
theorem modularAdjointIntegralNormalizedV_mul_inverse
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    GL2AdjointIntegralModel.integralNormalizedV p hp five_le_p *
      GL2AdjointIntegralModel.integralNormalizedVInv p hp five_le_p = 1 := by
  exact
    GL2AdjointIntegralModel.integralNormalizedV_mul_integralNormalizedVInv
      p hp five_le_p

theorem modularAdjointIntegralNormalizedV_inverse_mul
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    GL2AdjointIntegralModel.integralNormalizedVInv p hp five_le_p *
      GL2AdjointIntegralModel.integralNormalizedV p hp five_le_p = 1 := by
  exact
    GL2AdjointIntegralModel.integralNormalizedVInv_mul_integralNormalizedV
      p hp five_le_p

/-- The complementary principal chart of the exact represented integral
`GL₂ → PGL₂` quotient is a Laurent extension.  This is the second of the two
chart equivalences required before finite-cover faithful-flat descent. -/
noncomputable local instance modularAdjointIntegralChartVAlgebra
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    Algebra
      (Localization.Away
        (GL2AdjointIntegralModel.integralChartV p hp five_le_p))
      (Localization.Away
        (GL2AdjointIntegralModel.integralAdjointQuotientAlgHom p hp
          (GL2AdjointIntegralModel.integralChartV p hp five_le_p))) :=
  (GL2AdjointIntegralModel.integralChartVMap p hp five_le_p).toRingHom.toAlgebra

noncomputable def modularAdjointIntegralChartVAlgEquiv
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    LaurentPolynomial
        (Localization.Away
          (GL2AdjointIntegralModel.integralChartV p hp five_le_p)) ≃ₐ[
      Localization.Away
        (GL2AdjointIntegralModel.integralChartV p hp five_le_p)]
      Localization.Away
        (GL2AdjointIntegralModel.integralAdjointQuotientAlgHom p hp
          (GL2AdjointIntegralModel.integralChartV p hp five_le_p)) :=
  GL2AdjointIntegralModel.integralChartVAlgEquiv p hp five_le_p

/-- The fixed represented integral quotient `GL₂ → PGL₂` is
fppf-surjective at the exact production index. -/
theorem modularAdjointIntegralQuotient_isFppfSurjective
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    (GL2AdjointIntegralModel.integralAdjointQuotient p hp).IsFppfSurjective := by
  exact GL2AdjointIntegralModel.integralAdjointQuotient_isFppfSurjective
    p hp five_le_p

/-- Every field-valued fibre of the exact represented integral adjoint model
is connected.  This is descended from connected `GL₂` along the actual
base-changed fppf quotient and is an honest geometric prerequisite for the
still-open reductivity theorem. -/
theorem modularAdjointIntegral_hasConnectedFibres
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    (GL2AdjointIntegralModel.integralPGL2 p hp).HasConnectedFibres := by
  exact GL2AdjointIntegralModel.integralPGL2_hasConnectedFibres
    p hp five_le_p

/-- The exact represented integral adjoint model is smooth over `Z_(p)`,
proved from its two invariant principal charts. -/
theorem modularAdjointIntegral_isSmooth
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    (GL2AdjointIntegralModel.integralPGL2 p hp).IsSmooth := by
  exact GL2AdjointIntegralModel.integralPGL2_isSmooth p hp five_le_p

/-- The exact represented integral adjoint model has honest reductive
geometric fibres in its faithful adjoint representation. -/
theorem modularAdjointIntegral_hasReductiveGeometricFibres
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    StandardModularPGL2GeometricReductivity.ExactPGL2HasReductiveGeometricFibres
      p hp := by
  exact
    StandardModularPGL2GeometricReductivity.integralPGL2_hasReductiveGeometricFibres
      p hp five_le_p

/-- The exact production coroot cocharacter `t ↦ (t,t⁻¹)` inside the
represented rank-two diagonal torus over `Z_(p)`. -/
noncomputable def modularCoverIntegralA1CorootCocharacter
    (p : ℕ) (hp : p.Prime) :
    AffineGroupHopf.Hom
      (AffineGroupHopf.multiplicativeGroup (IntLocalizedAt p hp))
      (splitTorus (IntLocalizedAt p hp) 2) :=
  StandardModularIntegralA1RootDatum.standardCorootCocharacter
    (IntLocalizedAt p hp)

/-- At the exact production index, the coroot cocharacter is a represented
closed immersion. -/
theorem modularCoverIntegralA1CorootCocharacter_surjective
    (p : ℕ) (hp : p.Prime) :
    Function.Surjective
      (modularCoverIntegralA1CorootCocharacter p hp) := by
  exact
    StandardModularIntegralA1RootDatum.standardCorootCocharacter_surjective
      (IntLocalizedAt p hp)

/-- The exact character-lattice formula for the production coroot. -/
theorem modularCoverIntegralA1CorootCocharacter_torusCharacter
    (p : ℕ) (hp : p.Prime) (α : Fin 2 → ℤ) :
    modularCoverIntegralA1CorootCocharacter p hp
        (torusCharacter (IntLocalizedAt p hp) 2 α) =
      LaurentPolynomial.T (α 0 - α 1) := by
  exact
    StandardModularIntegralA1RootDatum.standardCorootCocharacter_torusCharacter
      (IntLocalizedAt p hp) α

/-- The reduced type-`A₁` root datum on the exact character and
cocharacter lattices used by the production diagonal torus. -/
noncomputable def modularCoverIntegralA1RootDatum
    (_p : ℕ) (_hp : _p.Prime) :
    RootDatum (Fin 2)
      StandardModularIntegralA1RootDatum.CharacterLattice
      StandardModularIntegralA1RootDatum.CocharacterLattice :=
  StandardModularIntegralA1RootDatum.standardRootDatum

/-- The exact production root datum is reduced. -/
theorem modularCoverIntegralA1RootDatum_isReduced
    (p : ℕ) (hp : p.Prime) :
    (modularCoverIntegralA1RootDatum p hp).IsReduced := by
  change StandardModularIntegralA1RootDatum.standardRootDatum.IsReduced
  infer_instance

/-- The positive root and positive coroot in the exact production datum pair
to `2`. -/
theorem modularCoverIntegralA1RootDatum_positive_pairing
    (p : ℕ) (hp : p.Prime) :
    (modularCoverIntegralA1RootDatum p hp).toLinearMap
        ((modularCoverIntegralA1RootDatum p hp).root 0)
      ((modularCoverIntegralA1RootDatum p hp).coroot 0) = 2 := by
  exact StandardModularIntegralA1RootDatum.positiveRoot_coroot_pairing

/-- On the entire production character lattice, the positive-root reflection
is the coordinate transposition realized by the standard Weyl element. -/
theorem modularCoverIntegralA1RootDatum_reflection_zero_apply
    (p : ℕ) (hp : p.Prime)
    (x : StandardModularIntegralA1RootDatum.CharacterLattice) :
    (modularCoverIntegralA1RootDatum p hp).reflection 0 x =
      StandardModularIntegralA1WeylAction.swapCoordinates x := by
  exact
    StandardModularIntegralA1WeylAction.standardRootDatum_reflection_zero_apply x

/-- On the entire production cocharacter lattice, the positive-root
coreflection is the same coordinate transposition. -/
theorem modularCoverIntegralA1RootDatum_coreflection_zero_apply
    (p : ℕ) (hp : p.Prime)
    (x : StandardModularIntegralA1RootDatum.CocharacterLattice) :
    (modularCoverIntegralA1RootDatum p hp).coreflection 0 x =
      StandardModularIntegralA1WeylAction.swapCoordinates x := by
  exact
    StandardModularIntegralA1WeylAction.standardRootDatum_coreflection_zero_apply x

/-- The contravariant character formula for the Weyl action on actual points
of the represented production diagonal torus. -/
theorem modularCoverIntegralA1Weyl_reflects_torusCharacter
    (p : ℕ) (hp : p.Prime)
    {A : Type} [CommRing A] [Algebra (IntLocalizedAt p hp) A]
    (a b : Aˣ)
    (x : StandardModularIntegralA1RootDatum.CharacterLattice) :
    StandardModularIntegralA1WeylAction.rankTwoTorusPoint
        (IntLocalizedAt p hp) b a
        (torusCharacter (IntLocalizedAt p hp) 2 x) =
      StandardModularIntegralA1WeylAction.rankTwoTorusPoint
        (IntLocalizedAt p hp) a b
        (torusCharacter (IntLocalizedAt p hp) 2
          ((modularCoverIntegralA1RootDatum p hp).reflection 0 x)) := by
  exact
    StandardModularIntegralA1WeylAction.rankTwoTorusPoint_reflection_torusCharacter
      (IntLocalizedAt p hp) a b x

/-- At the exact production base, conjugation by the actual represented
root-built Weyl point realizes the Mathlib root-datum coreflection on every
cocharacter of the diagonal torus. -/
theorem modularCoverIntegralA1RootBuiltWeyl_conjugates_diagonalCocharacter
    (p : ℕ) (hp : p.Prime)
    {A : Type} [CommRing A] [Algebra (IntLocalizedAt p hp) A]
    (x : StandardModularIntegralA1RootDatum.CocharacterLattice) (t : Aˣ) :
    StandardModularIntegralA1WeylAction.rootBuiltWeylPoint
          (IntLocalizedAt p hp) (A := A) *
        StandardModularIntegralA1WeylAction.diagonalCocharacterPoint
          (IntLocalizedAt p hp) x t *
        (StandardModularIntegralA1WeylAction.rootBuiltWeylPoint
          (IntLocalizedAt p hp) (A := A))⁻¹ =
      StandardModularIntegralA1WeylAction.diagonalCocharacterPoint
        (IntLocalizedAt p hp)
        ((modularCoverIntegralA1RootDatum p hp).coreflection 0 x) t := by
  exact
    StandardModularIntegralA1WeylAction.rootBuiltWeylPoint_conjugates_diagonalCocharacter
      (IntLocalizedAt p hp) x t

/-- At the exact production base, conjugation by the actual root-built Weyl
point sends every point of the represented positive root subgroup to the
corresponding point of the negative root subgroup. -/
theorem modularCoverIntegralA1RootBuiltWeyl_conjugates_upperRoot
    (p : ℕ) (hp : p.Prime)
    {A : Type} [CommRing A] [Algebra (IntLocalizedAt p hp) A]
    (x : A) :
    StandardModularIntegralA1WeylAction.rootBuiltWeylPoint
          (IntLocalizedAt p hp) (A := A) *
        StandardModularIntegralA1.upperImagePoint
          (IntLocalizedAt p hp) x *
        (StandardModularIntegralA1WeylAction.rootBuiltWeylPoint
          (IntLocalizedAt p hp) (A := A))⁻¹ =
      StandardModularIntegralA1.lowerImagePoint
        (IntLocalizedAt p hp) (-x) := by
  exact
    StandardModularIntegralA1WeylAction.rootBuiltWeylPoint_conjugates_upperRoot
      (IntLocalizedAt p hp) x

/-- At the exact production base, conjugation by the actual root-built Weyl
point sends every point of the represented negative root subgroup to the
corresponding point of the positive root subgroup. -/
theorem modularCoverIntegralA1RootBuiltWeyl_conjugates_lowerRoot
    (p : ℕ) (hp : p.Prime)
    {A : Type} [CommRing A] [Algebra (IntLocalizedAt p hp) A]
    (x : A) :
    StandardModularIntegralA1WeylAction.rootBuiltWeylPoint
          (IntLocalizedAt p hp) (A := A) *
        StandardModularIntegralA1.lowerImagePoint
          (IntLocalizedAt p hp) x *
        (StandardModularIntegralA1WeylAction.rootBuiltWeylPoint
          (IntLocalizedAt p hp) (A := A))⁻¹ =
      StandardModularIntegralA1.upperImagePoint
        (IntLocalizedAt p hp) (-x) := by
  exact
    StandardModularIntegralA1WeylAction.rootBuiltWeylPoint_conjugates_lowerRoot
      (IntLocalizedAt p hp) x

/-- The positive root in the exact production root datum is the actual
character through which the diagonal torus acts on the represented upper
root subgroup. -/
theorem modularCoverIntegralA1RootDatum_root_zero_eq_upperWeight
    (p : ℕ) (hp : p.Prime) :
    (modularCoverIntegralA1RootDatum p hp).root 0 =
      GL2SplitReductive.upperWeight := by
  simpa [modularCoverIntegralA1RootDatum] using
    StandardModularIntegralA1RootDatum.standardRootDatum_root_zero_eq_upperWeight

/-- The negative root in the exact production root datum is the actual
character through which the diagonal torus acts on the represented lower
root subgroup. -/
theorem modularCoverIntegralA1RootDatum_root_one_eq_lowerWeight
    (p : ℕ) (hp : p.Prime) :
    (modularCoverIntegralA1RootDatum p hp).root 1 =
      GL2SplitReductive.lowerWeight := by
  simpa [modularCoverIntegralA1RootDatum] using
    StandardModularIntegralA1RootDatum.standardRootDatum_root_one_eq_lowerWeight

/-- At the exact production index, the upper represented root subgroup has
the positive weight supplied by the reduced lattice root datum. -/
theorem modularCoverIntegralA1Presentation_upperRoot_weight_rootDatum
    (p : ℕ) (hp : p.Prime) :
    AffineGroupHopf.torusConjugationMap
        (modularCoverIntegralA1Presentation p hp).torus
        (modularCoverIntegralA1Presentation p hp).upperRoot =
      AffineGroupHopf.rootWeightMap
        ((modularCoverIntegralA1RootDatum p hp).root 0)
        (modularCoverIntegralA1Presentation p hp).upperRoot := by
  simpa [modularCoverIntegralA1RootDatum] using
    (StandardModularIntegralA1RootDatum.presentation_upperRoot_weight_rootDatum
      (IntLocalizedAt p hp)
      (modularCoverIntegralA1Presentation p hp))

/-- At the exact production index, the lower represented root subgroup has
the negative weight supplied by the reduced lattice root datum. -/
theorem modularCoverIntegralA1Presentation_lowerRoot_weight_rootDatum
    (p : ℕ) (hp : p.Prime) :
    AffineGroupHopf.torusConjugationMap
        (modularCoverIntegralA1Presentation p hp).torus
        (modularCoverIntegralA1Presentation p hp).lowerRoot =
      AffineGroupHopf.rootWeightMap
        ((modularCoverIntegralA1RootDatum p hp).root 1)
        (modularCoverIntegralA1Presentation p hp).lowerRoot := by
  simpa [modularCoverIntegralA1RootDatum] using
    (StandardModularIntegralA1RootDatum.presentation_lowerRoot_weight_rootDatum
      (IntLocalizedAt p hp)
      (modularCoverIntegralA1Presentation p hp))

/-- At the exact production index, evaluation on the represented positive
coroot agrees with the perfect pairing in the reduced lattice root datum. -/
theorem modularCoverIntegralA1CorootCocharacter_torusCharacter_eq_pairing
    (p : ℕ) (hp : p.Prime)
    (α : StandardModularIntegralA1RootDatum.CharacterLattice) :
    modularCoverIntegralA1CorootCocharacter p hp
        (torusCharacter (IntLocalizedAt p hp) 2 α) =
      LaurentPolynomial.T
        ((modularCoverIntegralA1RootDatum p hp).toLinearMap α
          ((modularCoverIntegralA1RootDatum p hp).coroot 0)) := by
  exact
    StandardModularIntegralA1RootDatum.standardCorootCocharacter_torusCharacter_eq_pairing
      (IntLocalizedAt p hp) α

/-- The rank-one coroot stored in the actual production presentation is the
literal composite of the production cocharacter with that presentation's
ambient diagonal torus. -/
theorem modularCoverIntegralA1Presentation_coroot_factors_through_torus
    (p : ℕ) (hp : p.Prime) :
    AffineGroupHopf.Hom.comp
        (modularCoverIntegralA1Presentation p hp).torus
        (modularCoverIntegralA1CorootCocharacter p hp) =
      (modularCoverIntegralA1Presentation p hp).rankOne.coroot := by
  change AffineGroupHopf.Hom.comp
      (GL2SplitReductive.diagonalTorus (R := IntLocalizedAt p hp))
      (StandardModularIntegralA1RootDatum.standardCorootCocharacter
        (IntLocalizedAt p hp)) =
    StandardModularIntegralA1.coroot (IntLocalizedAt p hp)
  exact
    StandardModularIntegralA1RootDatum.diagonalTorus_comp_standardCorootCocharacter
      (IntLocalizedAt p hp)

/-- The production integral datum has the same coroot after passage to any
field coefficient algebra, at the exact `p`-local indices used by M1. -/
theorem modularCoverIntegralA1Datum_coroot_baseChange
    (p : ℕ) (hp : p.Prime)
    (K : Type) [Field K] [Algebra (IntLocalizedAt p hp) K] :
    AffineGroupHopf.Hom.comp
        (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
          (Fin 2) (IntLocalizedAt p hp) K).symm.toBialgHom
        (AffineGroupHopf.Hom.comp
          (AffineGroupHopf.Hom.baseChange K
            (modularCoverIntegralA1Datum p hp).coroot)
          (multiplicativeGroupBaseChangeEquiv
            (IntLocalizedAt p hp) K).toBialgHom) =
      StandardModularIntegralA1.coroot K := by
  change AffineGroupHopf.Hom.comp
      (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
        (Fin 2) (IntLocalizedAt p hp) K).symm.toBialgHom
      (AffineGroupHopf.Hom.comp
        (AffineGroupHopf.Hom.baseChange K
          (StandardModularIntegralA1.coroot (IntLocalizedAt p hp)))
        (multiplicativeGroupBaseChangeEquiv
          (IntLocalizedAt p hp) K).toBialgHom) =
    StandardModularIntegralA1.coroot K
  exact StandardModularIntegralA1.coroot_baseChange_to_standard
    (R := IntLocalizedAt p hp) K

theorem modularCoverIntegralA1Presentation_upperRoot_baseChange
    (p : ℕ) (hp : p.Prime)
    (K : Type) [Field K] [Algebra (IntLocalizedAt p hp) K] :
    AffineGroupHopf.Hom.comp
        (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
          (Fin 2) (IntLocalizedAt p hp) K).symm.toBialgHom
        (AffineGroupHopf.Hom.comp
          (AffineGroupHopf.Hom.baseChange K
            (modularCoverIntegralA1Presentation p hp).upperRoot)
          (additiveGroupBaseChangeEquiv
            (IntLocalizedAt p hp) K).toBialgHom) =
      GL2SplitReductive.upperRoot (R := K) := by
  change AffineGroupHopf.Hom.comp
      (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
        (Fin 2) (IntLocalizedAt p hp) K).symm.toBialgHom
      (AffineGroupHopf.Hom.comp
        (AffineGroupHopf.Hom.baseChange K
          (GL2SplitReductive.upperRoot
            (R := IntLocalizedAt p hp)))
        (additiveGroupBaseChangeEquiv
          (IntLocalizedAt p hp) K).toBialgHom) =
    GL2SplitReductive.upperRoot (R := K)
  exact StandardModularIntegralA1Presentation.upperRoot_baseChange_to_standard
    (R := IntLocalizedAt p hp) K

theorem modularCoverIntegralA1Presentation_lowerRoot_baseChange
    (p : ℕ) (hp : p.Prime)
    (K : Type) [Field K] [Algebra (IntLocalizedAt p hp) K] :
    AffineGroupHopf.Hom.comp
        (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
          (Fin 2) (IntLocalizedAt p hp) K).symm.toBialgHom
        (AffineGroupHopf.Hom.comp
          (AffineGroupHopf.Hom.baseChange K
            (modularCoverIntegralA1Presentation p hp).lowerRoot)
          (additiveGroupBaseChangeEquiv
            (IntLocalizedAt p hp) K).toBialgHom) =
      GL2SplitReductive.lowerRoot (R := K) := by
  change AffineGroupHopf.Hom.comp
      (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
        (Fin 2) (IntLocalizedAt p hp) K).symm.toBialgHom
      (AffineGroupHopf.Hom.comp
        (AffineGroupHopf.Hom.baseChange K
          (GL2SplitReductive.lowerRoot
            (R := IntLocalizedAt p hp)))
        (additiveGroupBaseChangeEquiv
          (IntLocalizedAt p hp) K).toBialgHom) =
    GL2SplitReductive.lowerRoot (R := K)
  exact StandardModularIntegralA1Presentation.lowerRoot_baseChange_to_standard
    (R := IntLocalizedAt p hp) K

theorem modularCoverIntegralA1Presentation_torus_baseChange
    (p : ℕ) (hp : p.Prime)
    (K : Type) [Field K] [Algebra (IntLocalizedAt p hp) K] :
    AffineGroupHopf.Hom.comp
        (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
          (Fin 2) (IntLocalizedAt p hp) K).symm.toBialgHom
        (AffineGroupHopf.Hom.comp
          (AffineGroupHopf.Hom.baseChange K
            (modularCoverIntegralA1Presentation p hp).torus)
          (splitTorusBaseChangeEquiv (IntLocalizedAt p hp) K 2).toBialgHom) =
      GL2SplitReductive.diagonalTorus (R := K) := by
  change AffineGroupHopf.Hom.comp
      (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
        (Fin 2) (IntLocalizedAt p hp) K).symm.toBialgHom
      (AffineGroupHopf.Hom.comp
        (AffineGroupHopf.Hom.baseChange K
          (GL2SplitReductive.diagonalTorus
            (R := IntLocalizedAt p hp)))
        (splitTorusBaseChangeEquiv (IntLocalizedAt p hp) K 2).toBialgHom) =
    GL2SplitReductive.diagonalTorus (R := K)
  exact StandardModularIntegralA1Presentation.diagonalTorus_baseChange_to_standard
    (R := IntLocalizedAt p hp) K

/-- The standard modular cover model over `Z_(p)`, constructed without the
legacy reductivity predicate. -/
noncomputable def modularCoverIntegralModel (p : ℕ) (hp : p.Prime) :
    FixedStandardIntegralModelAtP p hp modularGroup :=
  FixedStandardIntegralModelAtP.generalLinearTwo p hp

/-- The standard distinct target model `GL_2 x G_m` over `Z_(p)`, likewise
constructed without the legacy reductivity predicate. -/
noncomputable def modularTargetIntegralModel (p : ℕ) (hp : p.Prime) :
    FixedStandardIntegralModelAtP p hp ModularCurveToricTarget.group :=
  FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative p hp

/- The exact target model used by production is smooth on its represented
   coordinate algebra.  This is the geometric prerequisite supplied by the
   fixed `GL₂ × Gₘ` construction; it does not close the separate reductivity,
   unramifiedness, or hyperspecial gates. -/
theorem modularTargetIntegralModel_isSmooth
    (p : ℕ) (hp : p.Prime) :
    (modularTargetIntegralModel p hp).model.IsSmooth := by
  simpa [modularTargetIntegralModel] using
    standardToricTargetModel_isSmooth p hp

/-- The actual cover level `GL_2(Z_p) <= GL_2(Q_p)`. -/
noncomputable def modularCoverPAdicLevel (p : ℕ) [Fact p.Prime] :
    PAdicLevel p (Fact.out) modularGroup :=
  ⟨(modularCoverIntegralModel p (Fact.out)).padicIntegralLevel p⟩

/-- The actual target level `(GL_2 x G_m)(Z_p) <=
(GL_2 x G_m)(Q_p)`. -/
noncomputable def modularTargetPAdicLevel (p : ℕ) [Fact p.Prime] :
    PAdicLevel p (Fact.out) ModularCurveToricTarget.group :=
  ⟨(modularTargetIntegralModel p (Fact.out)).padicIntegralLevel p⟩

/-- The canonical modular cover level at `p` is compact open. -/
theorem modularCoverPAdicLevel_isCompactOpen
    (p : ℕ) [Fact p.Prime] :
    (modularCoverPAdicLevel p).IsCompactOpen := by
  simpa [modularCoverPAdicLevel, modularCoverIntegralModel] using
    VasiuICM.fixedCoverPAdicLevel_isCompactOpen p (Fact.out)

/-- The canonical modular target level at `p` is compact open. -/
theorem modularTargetPAdicLevel_isCompactOpen
    (p : ℕ) [Fact p.Prime] :
    (modularTargetPAdicLevel p).IsCompactOpen := by
  simpa [modularTargetPAdicLevel, modularTargetIntegralModel] using
    VasiuICM.fixedTargetPAdicLevel_isCompactOpen p (Fact.out)

/-- The fixed target p-adic level maps into the fixed cover p-adic level under
the first projection. -/
theorem modularTargetPAdicLevel_mapsTo_cover
    (p : ℕ) [Fact p.Prime] :
    (modularTargetPAdicLevel p).MapsTo (modularCoverPAdicLevel p)
      ModularCurveToricTarget.toCover := by
  simpa [modularTargetPAdicLevel, modularCoverPAdicLevel,
    modularTargetIntegralModel, modularCoverIntegralModel] using
    fixedTargetPAdicLevel_mapsTo_cover p (Fact.out)

/-- The actual adjoint p-adic level, obtained as the image of the fixed cover
level under `GL_2 -> PGL_2`. -/
noncomputable def modularAdjointPAdicLevel (p : ℕ) [Fact p.Prime] :
    PAdicLevel p (Fact.out) ModularCurveShimura.adjointGroup :=
  standardModularAdjointPAdicLevel p (Fact.out)

/-- The canonical modular adjoint level at `p` is compact open. -/
theorem modularAdjointPAdicLevel_isCompactOpen
    (p : ℕ) [Fact p.Prime] :
    (modularAdjointPAdicLevel p).IsCompactOpen := by
  simpa [modularAdjointPAdicLevel] using
    standardModularAdjointPAdicLevel_isCompactOpen p (Fact.out)

/-- The fixed cover p-adic level maps onto the fixed adjoint image level. -/
theorem modularCoverPAdicLevel_mapsTo_adjoint
    (p : ℕ) [Fact p.Prime] :
    (modularCoverPAdicLevel p).MapsTo (modularAdjointPAdicLevel p)
      GL2Adjoint.adjointQuotient := by
  simpa [modularCoverPAdicLevel, modularAdjointPAdicLevel] using
    standardModularCoverPAdicLevel_mapsTo_adjoint p (Fact.out)

/-- The exact cover/closure model supplies a genuine unramified model at
`p`, and the named cover subgroup is literally its `Z_p`-points. -/
theorem modularCoverPAdicLevel_isHyperspecial
    (p : ℕ) [Fact p.Prime] :
    StandardModularUnramifiedHyperspecial.ExactCoverIsUnramifiedAtP
        p (Fact.out) ∧
      (modularCoverPAdicLevel p).subgroup =
        (modularCoverIntegralModel p (Fact.out)).padicIntegralLevel p := by
  refine ⟨StandardModularUnramifiedHyperspecial.exactCover_isUnramifiedAtP
    p (Fact.out), ?_⟩
  rfl

/-- The represented adjoint group has the exact smooth reductive integral
`PGL₂` model, and its independently defined integral-adjoint subgroup is
proved equal to that model's `Z_p`-points. -/
theorem modularAdjointPAdicLevel_isHyperspecial
    (p : ℕ) [Fact p.Prime] (five_le_p : 5 ≤ p) :
    StandardModularUnramifiedHyperspecial.ExactAdjointIsUnramifiedAtP
        p (Fact.out) ∧
      (modularAdjointPAdicLevel p).subgroup =
        (FixedStandardIntegralModelAtP.representedPGL2
          p (Fact.out)).padicIntegralLevel p := by
  refine ⟨StandardModularUnramifiedHyperspecial.exactAdjoint_isUnramifiedAtP
    p (Fact.out) five_le_p, ?_⟩
  simpa [modularAdjointPAdicLevel] using
    StandardModularPGL2Hyperspecial.standardModularAdjointPAdicLevel_is_exact_integral_points
      p

/-- The exact `GL₂ × Gₘ` target supplies a genuine unramified model at `p`,
and the named target subgroup is literally its `Z_p`-points. -/
theorem modularTargetPAdicLevel_isHyperspecial
    (p : ℕ) [Fact p.Prime] :
    StandardModularUnramifiedHyperspecial.ExactTargetIsUnramifiedAtP
        p (Fact.out) ∧
      (modularTargetPAdicLevel p).subgroup =
        (modularTargetIntegralModel p (Fact.out)).padicIntegralLevel p := by
  refine ⟨StandardModularUnramifiedHyperspecial.exactTarget_isUnramifiedAtP
    p (Fact.out), ?_⟩
  rfl

/-- The actual finite adele ring of the modular reflex field `Q`. -/
noncomputable abbrev modularFiniteAdeleRing := RationalFiniteAdeleRing

/-- The ring-level integral finite-adele locus `\prod_v Z_v` inside `A_f`.

This is not yet the compact-open subgroup of represented group points
`G(A_f)`: it is the finite-adele ring-level object that the next point-space
topology construction must transport through the fixed standard group models. -/
noncomputable def modularIntegralFiniteAdeleSet :
    Set modularFiniteAdeleRing :=
  rationalFiniteAdeleIntegralSet

theorem modularIntegralFiniteAdeleSet_isOpen :
    IsOpen modularIntegralFiniteAdeleSet :=
  rationalFiniteAdeleIntegralSet_isOpen

/-- The explicit evaluation topology on modular cover finite-adele points. -/
noncomputable def modularCoverFiniteAdelePointTopology :
    TopologicalSpace (modularGroup.Points modularFiniteAdeleRing) :=
  AffineGroupHopf.Points.evaluationTopology modularGroup modularFiniteAdeleRing

/-- The explicit evaluation topology on modular target finite-adele points. -/
noncomputable def modularTargetFiniteAdelePointTopology :
    TopologicalSpace (ModularCurveToricTarget.group.Points modularFiniteAdeleRing) :=
  AffineGroupHopf.Points.evaluationTopology
    ModularCurveToricTarget.group modularFiniteAdeleRing

theorem modularCoverFiniteAdelePoint_eval_continuous
    (x : modularGroup.Coord) :
    @Continuous (modularGroup.Points modularFiniteAdeleRing) modularFiniteAdeleRing
      modularCoverFiniteAdelePointTopology _ (fun f => f x) :=
  AffineGroupHopf.Points.evaluation_continuous modularGroup
    modularFiniteAdeleRing x

/-- The production cover level `GL₂(Z_p)K^p(3)` in finite-adelic points. -/
noncomputable def modularCoverFiniteAdelicLevel
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    FiniteAdelicLevel modularGroup :=
  standardModularCoverPrimeToPFiniteAdelicLevel p hp
    (ModularPrincipalLevelIndex.three p hp five_le_p)

theorem modularCoverFiniteAdelicLevel_isOpen
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    @IsOpen (modularGroup.Points modularFiniteAdeleRing)
      modularCoverFiniteAdelePointTopology
      ((modularCoverFiniteAdelicLevel p hp five_le_p).subgroup :
        Set (modularGroup.Points modularFiniteAdeleRing)) :=
  (standardModularCoverPrimeToPFiniteAdelicLevel_isCompactOpen p hp
    (ModularPrincipalLevelIndex.three p hp five_le_p)).2

/-- The canonical modular cover level in finite-adelic points is compact
open. -/
theorem modularCoverFiniteAdelicLevel_isCompactOpen :
    ∀ (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p),
    (modularCoverFiniteAdelicLevel p hp five_le_p).IsCompactOpen := by
  intro p hp five_le_p
  simpa [modularCoverFiniteAdelicLevel] using
    standardModularCoverPrimeToPFiniteAdelicLevel_isCompactOpen p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p)

/-- The actual integral finite-adelic level of the distinct target
`GL_2 x G_m`. -/
noncomputable def modularTargetFiniteAdelicLevel
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    FiniteAdelicLevel ModularCurveToricTarget.group :=
  toricTargetPrimeToPFiniteAdelicLevel p hp
    (ModularPrincipalLevelIndex.three p hp five_le_p)

theorem modularTargetFiniteAdelicLevel_isOpen
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    @IsOpen (ModularCurveToricTarget.group.Points modularFiniteAdeleRing)
      modularTargetFiniteAdelePointTopology
      ((modularTargetFiniteAdelicLevel p hp five_le_p).subgroup :
        Set (ModularCurveToricTarget.group.Points modularFiniteAdeleRing)) :=
  (toricTargetPrimeToPFiniteAdelicLevel_isCompactOpen p hp
    (ModularPrincipalLevelIndex.three p hp five_le_p)).2

/-- The canonical modular target level in finite-adelic points is compact
open. -/
theorem modularTargetFiniteAdelicLevel_isCompactOpen :
    ∀ (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p),
    (modularTargetFiniteAdelicLevel p hp five_le_p).IsCompactOpen := by
  intro p hp five_le_p
  simpa [modularTargetFiniteAdelicLevel] using
    toricTargetPrimeToPFiniteAdelicLevel_isCompactOpen p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p)

/-- The constructed target finite-adelic level maps into the constructed cover
level under the first projection. -/
theorem modularTargetFiniteAdelicLevel_mapsTo_cover
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    (modularTargetFiniteAdelicLevel p hp five_le_p).MapsTo
      (modularCoverFiniteAdelicLevel p hp five_le_p)
      ModularCurveToricTarget.toCover := by
  simpa [modularTargetFiniteAdelicLevel, modularCoverFiniteAdelicLevel] using
    toricTargetPrimeToPFiniteAdelicLevel_mapsTo_cover p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p)

/-- The actual adjoint full finite-adelic level, obtained as the image of the
fixed cover level under `GL_2 -> PGL_2`. -/
noncomputable def modularAdjointFiniteAdelicLevel
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    FiniteAdelicLevel ModularCurveShimura.adjointGroup :=
  standardModularAdjointPrimeToPFiniteAdelicLevel p hp
    (ModularPrincipalLevelIndex.three p hp five_le_p)

/-- The canonical full finite-adelic adjoint level is compact open. -/
theorem modularAdjointFiniteAdelicLevel_isCompactOpen :
    ∀ (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p),
    (modularAdjointFiniteAdelicLevel p hp five_le_p).IsCompactOpen := by
  intro p hp five_le_p
  simpa [modularAdjointFiniteAdelicLevel] using
    standardModularAdjointPrimeToPFiniteAdelicLevel_isCompactOpen p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p)

/-- The fixed cover finite-adelic level maps onto the fixed adjoint image
level. -/
theorem modularCoverFiniteAdelicLevel_mapsTo_adjoint
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    (modularCoverFiniteAdelicLevel p hp five_le_p).MapsTo
      (modularAdjointFiniteAdelicLevel p hp five_le_p)
      GL2Adjoint.adjointQuotient := by
  simpa [modularCoverFiniteAdelicLevel, modularAdjointFiniteAdelicLevel] using
    standardModularCoverPrimeToPFiniteAdelicLevel_mapsTo_adjoint p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p)

/-- The direct integral cover level away from `p`. -/
noncomputable def modularCoverAwayFromPLevel
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    AwayFromPLevel p hp modularGroup :=
  standardModularCoverPrimeToPPrincipalLevel p hp
    (ModularPrincipalLevelIndex.three p hp five_le_p)

/-- The direct integral target level away from `p`. -/
noncomputable def modularTargetAwayFromPLevel
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    AwayFromPLevel p hp ModularCurveToricTarget.group :=
  toricTargetPrimeToPAwayFromPLevel p hp
    (ModularPrincipalLevelIndex.three p hp five_le_p)

/-- The adjoint image of the direct integral cover level away from `p`. -/
noncomputable def modularAdjointAwayFromPLevel
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    AwayFromPLevel p hp ModularCurveShimura.adjointGroup :=
  standardModularAdjointPrimeToPAwayFromPLevel p hp
    (ModularPrincipalLevelIndex.three p hp five_le_p)

/-- The canonical adjoint level away from `p` is compact open. -/
theorem modularAdjointAwayFromPLevel_isCompactOpen
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    (modularAdjointAwayFromPLevel p hp five_le_p).IsCompactOpen := by
  simpa [modularAdjointAwayFromPLevel] using
    standardModularAdjointPrimeToPAwayFromPLevel_isCompactOpen p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p)

/-- The direct integral cover level away from `p` is compact open. -/
theorem modularCoverAwayFromPLevel_isCompactOpen
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    (modularCoverAwayFromPLevel p hp five_le_p).IsCompactOpen := by
  simpa [modularCoverAwayFromPLevel] using
    standardModularCoverPrimeToPPrincipalLevel_isCompactOpen p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p)

/-- The direct integral target level away from `p` is compact open. -/
theorem modularTargetAwayFromPLevel_isCompactOpen
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    (modularTargetAwayFromPLevel p hp five_le_p).IsCompactOpen := by
  simpa [modularTargetAwayFromPLevel] using
    toricTargetPrimeToPAwayFromPLevel_isCompactOpen p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p)

/-- The direct target level away from `p` maps into the direct cover level. -/
theorem modularTargetAwayFromPLevel_mapsTo_cover
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    (modularTargetAwayFromPLevel p hp five_le_p).MapsTo
      (modularCoverAwayFromPLevel p hp five_le_p)
      ModularCurveToricTarget.toCover := by
  simpa [modularTargetAwayFromPLevel, modularCoverAwayFromPLevel] using
    toricTargetPrimeToPAwayFromPLevel_mapsTo_cover p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p)

/-- The direct cover level maps onto its fixed adjoint image level. -/
theorem modularCoverAwayFromPLevel_mapsTo_adjoint
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    (modularCoverAwayFromPLevel p hp five_le_p).MapsTo
      (modularAdjointAwayFromPLevel p hp five_le_p)
      GL2Adjoint.adjointQuotient := by
  simpa [modularCoverAwayFromPLevel, modularAdjointAwayFromPLevel] using
    standardModularCoverPrimeToPPrincipalLevel_mapsTo_adjoint p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p)

theorem modularTargetFiniteAdelePoint_eval_continuous
    (x : ModularCurveToricTarget.group.Coord) :
    @Continuous (ModularCurveToricTarget.group.Points modularFiniteAdeleRing)
      modularFiniteAdeleRing modularTargetFiniteAdelePointTopology _
      (fun f => f x) :=
  AffineGroupHopf.Points.evaluation_continuous
    ModularCurveToricTarget.group modularFiniteAdeleRing x

/-- The already constructed full point-set Shimura tower. This is not the
complex Shimura scheme required by the canonical-model stage. -/
abbrev modularPointSetTower := ModularCurveShimura.ComplexShimuraTowerPoints

/-- The standard CM point currently available on the point-set tower. -/
noncomputable def standardCMPoint : modularPointSetTower :=
  ModularCurveShimura.standardSpecialTowerPoint

theorem standardCMPoint_isSpecial :
    ModularCurveShimura.IsSpecialTowerPoint standardCMPoint :=
  ModularCurveShimura.standardSpecialTowerPoint_isSpecial

/-- The exact full-level cover quotient admits an actual Hodge-domain
representative at finite-adelic coordinate `1`.  This is the quotient-level
strong-approximation input for the still-open analytic modular uniformization;
it is not itself a canonical-model theorem. -/
noncomputable def modularFullLevelIdentityRepresentative
    (x : ModularCurveShimura.ComplexShimuraPoints
      StandardModularFullLevelComplexReduction.fullLevel) :
    ModularCurveShimura.HodgeDomain :=
  StandardModularFullLevelComplexReduction.identityRepresentative x

theorem modularFullLevelIdentityRepresentative_spec
    (x : ModularCurveShimura.ComplexShimuraPoints
      StandardModularFullLevelComplexReduction.fullLevel) :
    x = Quotient.mk (ModularCurveShimura.complexUniformizationSetoid
      StandardModularFullLevelComplexReduction.fullLevel)
      (modularFullLevelIdentityRepresentative x, 1) :=
  StandardModularFullLevelComplexReduction.identityRepresentative_spec x

/-- The full-level reduction is consumed here as an actual equivalence with
the represented rational Hodge quotient.  The analytic comparison with the
modular `j`-line remains a separate Gate 3C obligation. -/
noncomputable def modularFullLevelRationalHodgeEquiv :
    StandardModularFullLevelComplexReduction.RationalHodgeQuotient ≃
      ModularCurveShimura.ComplexShimuraPoints
        StandardModularFullLevelComplexReduction.fullLevel :=
  StandardModularFullLevelComplexReduction.fullLevelRationalHodgeEquiv

/-- The actual period coordinate of a represented modular Hodge point.  This
is the point-level input for the still-open comparison of the normalized
rational Hodge quotient with the complex `j`-line. -/
noncomputable def modularHodgePeriod
    (J : ModularCurveShimura.HodgeDomain) : ℂ :=
  StandardModularHodgePeriod.period J

theorem modularHodgePeriod_im_ne_zero
    (J : ModularCurveShimura.HodgeDomain) :
    (modularHodgePeriod J).im ≠ 0 :=
  StandardModularHodgePeriod.period_im_ne_zero J

/-- The represented modular Hodge domain is exactly the non-real period
coordinate space.  This is the point-level comparison input for the pending
period-lattice/elliptic-moduli identification. -/
noncomputable def modularHodgePeriodEquiv :
    ModularCurveShimura.HodgeDomain ≃
      StandardModularPeriodCoordinate.NonRealComplex where
  toFun J := ⟨modularHodgePeriod J, modularHodgePeriod_im_ne_zero J⟩
  invFun := StandardModularPeriodCoordinate.hodgePointOfPeriod
  left_inv J := by
    apply Subtype.ext
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    have hmatrix := StandardModularPeriodCoordinate.coordinateMatrix_period J
    simpa [modularHodgePeriod, StandardModularPeriodCoordinate.hodgePointOfPeriod,
      StandardModularPeriodCoordinate.coordinateGL] using
      congrArg (fun M : StandardModularPeriodCoordinate.HodgeMatrix => M i j)
        hmatrix
  right_inv τ := by
    apply Subtype.ext
    simpa [modularHodgePeriod] using
      StandardModularPeriodCoordinate.period_hodgePointOfPeriod τ

theorem modularHodgePeriod_rationalConjugation
    (q : ModularCurveShimura.RationalGL2)
    (J : ModularCurveShimura.HodgeDomain) :
    modularHodgePeriod
        (StandardModularHodgePeriod.rationalConjugateHodgePoint q J) =
      (((ModularCurveShimura.rationalToRealGL2 q :
          StandardModularHodgePeriod.HodgeMatrix) 0 0 : ℂ) *
          modularHodgePeriod J -
        ((ModularCurveShimura.rationalToRealGL2 q :
          StandardModularHodgePeriod.HodgeMatrix) 0 1 : ℂ)) /
        (((ModularCurveShimura.rationalToRealGL2 q :
          StandardModularHodgePeriod.HodgeMatrix) 1 1 : ℂ) -
          ((ModularCurveShimura.rationalToRealGL2 q :
            StandardModularHodgePeriod.HodgeMatrix) 1 0 : ℂ) *
            modularHodgePeriod J) := by
  simpa [modularHodgePeriod] using
    StandardModularHodgePeriod.period_rational_conjugation q J

/-- The normalized full-level rational Hodge relation is generated by the
actual represented integral matrix group.  This is the exact stabilizer
input for the pending descent of the classical modular `j`-invariant. -/
theorem modularRationalHodgeRel_iff_exists_integralMatrixPoint
    (x y : ModularCurveShimura.HodgeDomain) :
    StandardModularFullLevelComplexReduction.rationalHodgeRel x y ↔
      ∃ z : StandardModularFullLevelReduction.IntegralMatrixGL2,
        y.1 = ModularCurveShimura.rationalToRealGL2
            (StandardModularRationalHodgeStabilizer.integralMatrixPoint z) * x.1 *
          (ModularCurveShimura.rationalToRealGL2
            (StandardModularRationalHodgeStabilizer.integralMatrixPoint z))⁻¹ :=
  StandardModularRationalHodgeStabilizer.rationalHodgeRel_iff_exists_integralMatrixPoint
    x y

/-! The non-real period now produces an actual complex period pair and its
integral lattice.  The scaled lattice inclusion is the first honest
elliptic-moduli comparison datum; it is stronger than merely recording the
fractional-linear period formula and remains indexed by the represented
integral matrix. -/
noncomputable def modularHodgePeriodPair
    (J : ModularCurveShimura.HodgeDomain) : PeriodPair :=
  StandardModularEllipticLattice.periodPair J

noncomputable def modularHodgePeriodLattice
    (J : ModularCurveShimura.HodgeDomain) : Submodule ℤ ℂ :=
  StandardModularEllipticLattice.periodLattice J

theorem modularHodgePeriodLattice_mem_iff
    (J : ModularCurveShimura.HodgeDomain) (z : ℂ) :
    z ∈ modularHodgePeriodLattice J ↔
      ∃ m n : ℤ, m * (1 : ℂ) + n * modularHodgePeriod J = z := by
  simpa [modularHodgePeriodLattice, modularHodgePeriod] using
    (StandardModularEllipticLattice.periodLattice_mem_iff J z)

theorem modularHodgePeriodLattice_scaled_mem
    (z : StandardModularFullLevelReduction.IntegralMatrixGL2)
    (J : ModularCurveShimura.HodgeDomain) {w : ℂ}
    (hw : w ∈ modularHodgePeriodLattice
      (StandardModularHodgePeriod.rationalConjugateHodgePoint
        (StandardModularRationalHodgeStabilizer.integralMatrixPoint z) J)) :
    ((z 1 1 : ℤ) : ℂ) * w - ((z 1 0 : ℤ) : ℂ) * modularHodgePeriod J * w ∈
      modularHodgePeriodLattice J := by
  simpa [modularHodgePeriodLattice, modularHodgePeriod] using
    (StandardModularEllipticLattice.scaled_periodLattice_mem z J
      (w := w) (by simpa [modularHodgePeriodLattice] using hw))

theorem modularHodgePeriodLattice_scaled_mem_iff
    (z : StandardModularFullLevelReduction.IntegralMatrixGL2)
    (J : ModularCurveShimura.HodgeDomain) {w : ℂ} :
    w ∈ modularHodgePeriodLattice
        (StandardModularHodgePeriod.rationalConjugateHodgePoint
          (StandardModularRationalHodgeStabilizer.integralMatrixPoint z) J) ↔
      (((z 1 1 : ℤ) : ℂ) - ((z 1 0 : ℤ) : ℂ) * modularHodgePeriod J) * w ∈
        modularHodgePeriodLattice J := by
  simpa [modularHodgePeriodLattice, modularHodgePeriod] using
    (StandardModularEllipticLattice.scaled_periodLattice_mem_iff z J
      (w := w))

theorem modularHodgePeriodLattice_scaled_preimage_eq
    (z : StandardModularFullLevelReduction.IntegralMatrixGL2)
    (J : ModularCurveShimura.HodgeDomain) :
    {w : ℂ |
        (((z 1 1 : ℤ) : ℂ) - ((z 1 0 : ℤ) : ℂ) * modularHodgePeriod J) * w ∈
          modularHodgePeriodLattice J} =
      (modularHodgePeriodLattice
        (StandardModularHodgePeriod.rationalConjugateHodgePoint
          (StandardModularRationalHodgeStabilizer.integralMatrixPoint z) J) :
        Set ℂ) := by
  simpa [modularHodgePeriodLattice, modularHodgePeriod] using
    (StandardModularEllipticLattice.scaled_periodLattice_preimage_eq z J)

/-! The represented period lattice now has an actual homothety moduli class.
The comparison with the algebraic Weierstrass moduli in the `j`-line remains
the next Gate 3C theorem. -/
noncomputable def modularHodgePeriodLatticeModuliClass
    (J : ModularCurveShimura.HodgeDomain) :
    StandardModularEllipticLatticeModuli.PeriodLatticeModuli :=
  StandardModularEllipticLatticeModuli.periodLatticeModuliClass J

theorem modularHodgePeriodLatticeModuliClass_integral_invariant
    (z : StandardModularFullLevelReduction.IntegralMatrixGL2)
    (J : ModularCurveShimura.HodgeDomain) :
    modularHodgePeriodLatticeModuliClass
        (StandardModularHodgePeriod.rationalConjugateHodgePoint
          (StandardModularRationalHodgeStabilizer.integralMatrixPoint z) J) =
      modularHodgePeriodLatticeModuliClass J := by
  simpa [modularHodgePeriodLatticeModuliClass] using
    (StandardModularEllipticLatticeModuli.periodLatticeModuliClass_integral_invariant
      z J)

/-! The exact integral invariance now descends through the represented
rational Hodge quotient and then across the full-level quotient equivalence.
This is the quotient-level period object used by the pending comparison with
the complex elliptic Weierstrass moduli. -/
noncomputable def modularRationalHodgePeriodLatticeModuliClass
    (x : StandardModularFullLevelComplexReduction.RationalHodgeQuotient) :
    StandardModularEllipticLatticeModuli.PeriodLatticeModuli :=
  StandardModularPeriodLatticeQuotient.rationalHodgePeriodLatticeModuliClass x

@[simp]
theorem modularRationalHodgePeriodLatticeModuliClass_mk
    (J : ModularCurveShimura.HodgeDomain) :
    modularRationalHodgePeriodLatticeModuliClass
      (Quotient.mk StandardModularFullLevelComplexReduction.rationalHodgeSetoid J) =
        modularHodgePeriodLatticeModuliClass J := by
  rfl

noncomputable def modularFullLevelPeriodLatticeModuliClass
    (x : ModularCurveShimura.ComplexShimuraPoints
      StandardModularFullLevelComplexReduction.fullLevel) :
    StandardModularEllipticLatticeModuli.PeriodLatticeModuli :=
  StandardModularPeriodLatticeQuotient.fullLevelPeriodLatticeModuliClass x

theorem modularFullLevelPeriodLatticeModuliClass_identityRepresentative
    (x : ModularCurveShimura.ComplexShimuraPoints
      StandardModularFullLevelComplexReduction.fullLevel) :
    modularFullLevelPeriodLatticeModuliClass x =
      modularHodgePeriodLatticeModuliClass
        (modularFullLevelIdentityRepresentative x) := by
  rfl

/-! The represented period lattice now supplies an actual short Weierstrass
equation and actual `℘`-points on it.  The nonzero discriminant theorem needed
to enter the elliptic-model moduli quotient remains the next analytic edge. -/
noncomputable def modularPeriodWeierstrassModel
    (J : ModularCurveShimura.HodgeDomain) : WeierstrassCurve ℂ :=
  StandardModularPeriodWeierstrass.model J

theorem modularPeriodWeierstrassModel_delta
    (J : ModularCurveShimura.HodgeDomain) :
    (modularPeriodWeierstrassModel J).Δ =
      (modularHodgePeriodPair J).g₂ ^ 3 - 27 * (modularHodgePeriodPair J).g₃ ^ 2 := by
  simpa [modularPeriodWeierstrassModel, modularHodgePeriodPair] using
    StandardModularPeriodWeierstrass.model_delta J

theorem modularPeriodWeierstrassModel_isElliptic_iff_delta_ne_zero
    (J : ModularCurveShimura.HodgeDomain) :
    (modularPeriodWeierstrassModel J).IsElliptic ↔
      (modularHodgePeriodPair J).g₂ ^ 3 -
          27 * (modularHodgePeriodPair J).g₃ ^ 2 ≠ 0 := by
  simpa [modularPeriodWeierstrassModel, modularHodgePeriodPair] using
    StandardModularPeriodWeierstrass.model_isElliptic_iff_delta_ne_zero J

/-- The represented first half-period gives one concrete simple root of the
associated cubic.  This is a local input toward, but not yet the full proof
of, nonvanishing of the lattice discriminant. -/
theorem modularPeriodPair_halfPeriod_cubic_root_simple
    (J : ModularCurveShimura.HodgeDomain) :
    12 * (PeriodPair.weierstrassP (modularHodgePeriodPair J)
      ((modularHodgePeriodPair J).ω₁ / 2)) ^ 2 -
        (modularHodgePeriodPair J).g₂ ≠ 0 := by
  simpa [modularHodgePeriodPair] using
    StandardModularPeriodWeierstrass.weierstrassP_halfPeriod_cubic_root_simple
      (StandardModularEllipticLattice.periodPair J)

theorem modularPeriodPair_halfPeriod_cubic_roots_simple
    (J : ModularCurveShimura.HodgeDomain) :
    (12 * (PeriodPair.weierstrassP (modularHodgePeriodPair J)
      ((modularHodgePeriodPair J).ω₁ / 2)) ^ 2 -
        (modularHodgePeriodPair J).g₂ ≠ 0) ∧
      (12 * (PeriodPair.weierstrassP (modularHodgePeriodPair J)
        ((modularHodgePeriodPair J).ω₂ / 2)) ^ 2 -
          (modularHodgePeriodPair J).g₂ ≠ 0) ∧
      (12 * (PeriodPair.weierstrassP (modularHodgePeriodPair J)
        (((modularHodgePeriodPair J).ω₁ + (modularHodgePeriodPair J).ω₂) / 2)) ^ 2 -
          (modularHodgePeriodPair J).g₂ ≠ 0) := by
  simpa [modularHodgePeriodPair] using
    StandardModularPeriodWeierstrass.weierstrassP_halfPeriod_cubic_roots_simple
      (StandardModularEllipticLattice.periodPair J)

/-! The exact represented consequence of a vanishing period discriminant is
now exposed at the production indices.  It reduces the remaining
nonvanishing theorem to genuine pairwise separation of the three represented
half-period branch values. -/
theorem modularPeriodPair_halfPeriod_values_eq_of_delta_eq_zero
    (J : ModularCurveShimura.HodgeDomain)
    (hΔ : (modularHodgePeriodPair J).g₂ ^ 3 -
        27 * (modularHodgePeriodPair J).g₃ ^ 2 = 0) :
    PeriodPair.weierstrassP (modularHodgePeriodPair J)
        ((modularHodgePeriodPair J).ω₁ / 2) =
        PeriodPair.weierstrassP (modularHodgePeriodPair J)
          ((modularHodgePeriodPair J).ω₂ / 2) ∧
      PeriodPair.weierstrassP (modularHodgePeriodPair J)
          ((modularHodgePeriodPair J).ω₁ / 2) =
        PeriodPair.weierstrassP (modularHodgePeriodPair J)
          (((modularHodgePeriodPair J).ω₁ +
            (modularHodgePeriodPair J).ω₂) / 2) := by
  simpa [modularHodgePeriodPair] using
    StandardModularPeriodWeierstrass.weierstrassP_halfPeriod_values_eq_of_delta_eq_zero
      (StandardModularEllipticLattice.periodPair J) hΔ

/-- The exact represented contrapositive: separation of the first two
half-period values proves the displayed lattice discriminant is nonzero.  The
separation theorem itself remains the open analytic Gate 3C dependency. -/
theorem modularPeriodPair_delta_ne_zero_of_halfPeriod_value_ne
    (J : ModularCurveShimura.HodgeDomain)
    (hsep : PeriodPair.weierstrassP (modularHodgePeriodPair J)
        ((modularHodgePeriodPair J).ω₁ / 2) ≠
      PeriodPair.weierstrassP (modularHodgePeriodPair J)
        ((modularHodgePeriodPair J).ω₂ / 2)) :
    (modularHodgePeriodPair J).g₂ ^ 3 -
        27 * (modularHodgePeriodPair J).g₃ ^ 2 ≠ 0 := by
  simpa [modularHodgePeriodPair] using
    StandardModularPeriodWeierstrass.weierstrassP_delta_ne_zero_of_halfPeriod_value_ne
      (StandardModularEllipticLattice.periodPair J) hsep

/-- The exact represented half-period points are pairwise distinct modulo the
period lattice.  This closes the elementary two-torsion indexing sub-obligation
but does not yet provide the missing separation of their `℘`-values. -/
theorem modularPeriodPair_halfPeriod_points_pairwise_distinct_mod_lattice
    (J : ModularCurveShimura.HodgeDomain) :
    (¬ ∃ l : (modularHodgePeriodPair J).lattice,
      (modularHodgePeriodPair J).ω₁ / 2 =
        (modularHodgePeriodPair J).ω₂ / 2 + l) ∧
    (¬ ∃ l : (modularHodgePeriodPair J).lattice,
      (modularHodgePeriodPair J).ω₁ / 2 =
        ((modularHodgePeriodPair J).ω₁ +
          (modularHodgePeriodPair J).ω₂) / 2 + l) ∧
    (¬ ∃ l : (modularHodgePeriodPair J).lattice,
      (modularHodgePeriodPair J).ω₂ / 2 =
        ((modularHodgePeriodPair J).ω₁ +
          (modularHodgePeriodPair J).ω₂) / 2 + l) := by
  simpa [modularHodgePeriodPair] using
    StandardModularPeriodWeierstrass.half_period_points_pairwise_distinct_mod_lattice
      (StandardModularEllipticLattice.periodPair J)

noncomputable def modularPeriodWeierstrassPoint
    (J : ModularCurveShimura.HodgeDomain) (z : ℂ) : ℂ × ℂ :=
  StandardModularPeriodWeierstrass.point J z

theorem modularPeriodWeierstrassPoint_on_model
    (J : ModularCurveShimura.HodgeDomain) (z : ℂ)
    (hz : z ∉ (modularHodgePeriodPair J).lattice) :
    (modularPeriodWeierstrassPoint J z).2 ^ 2 =
      (modularPeriodWeierstrassPoint J z).1 ^ 3 +
        (modularPeriodWeierstrassModel J).a₄ *
          (modularPeriodWeierstrassPoint J z).1 +
        (modularPeriodWeierstrassModel J).a₆ := by
  simpa [modularPeriodWeierstrassPoint, modularPeriodWeierstrassModel,
    modularHodgePeriodPair] using
    StandardModularPeriodWeierstrass.point_on_model J z hz

/-- The standard modular symplectic space has positive dimension. -/
theorem modularPositiveDimension (p : ℕ) (hp : p.Prime) :
    0 < Module.finrank ℚ (ModularCurveGoodLattice.space p hp).W :=
  StandardModularM1Nondegeneracy.positiveDimension p hp

/-- The standard modular cover has a genuine nonzero root subgroup. -/
noncomputable def modularNonemptyRootSystem :
    NonemptyRootSubgroupWitness modularGroup :=
  StandardModularM1Nondegeneracy.nonemptyRootSystem

/-- The standard modular symplectic representation is nontrivial. -/
theorem modularSymplecticRepresentation_nontrivial
    (p : ℕ) (hp : p.Prime) :
    ∃ g : modularGroup.Points ℚ,
      (ModularCurveGoodLattice.embedding p hp).f g ≠ 1 :=
  StandardModularM1Nondegeneracy.symplecticRepresentation_nontrivial p hp

/-! ## Indexed M1 assembly -/

open CategoryTheory AlgebraicGeometry
open ModularCurveLiteralSemantics

variable {p : ℕ} {hp : p.Prime}
variable (B : ModelGeometryBoundary boundary)
variable (five_le_p : 5 ≤ p)
variable (baseModel : IntegralModelScheme (basePrime p hp).localRing)
variable (baseModel_isICM : B.IsIntegralCanonicalModel
  ModularCurveShimura.adjointGroup
  (modularAdjointFiniteAdelicLevel p hp five_le_p)
  (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) baseModel)
variable (baseTower : FiniteLevelTower (basePrime p hp).localRing baseModel)
/-! The cover model, the generic-to-model morphism, the normalization morphism,
its factorization over `Spec O_(v)`, and the proof that it is a normalization
are no longer caller inputs: they are the single relative normalization
constructed in `StandardModularCoverNormalization` from the base integral
canonical model and Deligne functoriality.  The two remaining cover inputs are
Va3 6.1.2's deep clauses, now stated at the internally constructed objects. -/
variable (coverModel_proEtale :
  ProEtale.IsVasiuProEtaleCover
    (coverNormalizationMorphism B five_le_p
      baseModel baseModel_isICM))
variable (coverModel_isICM : B.IsIntegralCanonicalModel
  ModularCurveShimura.rationalGroup
  (modularCoverFiniteAdelicLevel p hp five_le_p)
  (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)
  (coverNormalizationModel B five_le_p baseModel
    baseModel_isICM))

/-- The canonical modular transfer carrier, with all proved group, integral
model, and adelic-level fields fixed.  Its arguments are exactly the remaining
model-geometry and source-theorem inputs. -/
noncomputable def modularTransferData :
    CorrectedPreabelianTransferData p hp boundary
      StandardModularGoodEmbedding.rankTwoBoundary B :=
  correctedPreabelianTransferDataOfBase
    (p := p) (hp := hp) B five_le_p baseModel baseModel_isICM baseTower
    coverModel_proEtale coverModel_isICM

/-- The all-level cover of this finite-level transfer datum is the identity (iteration 4, T2b):
the modular productions supply no genuine all-level object yet. -/
instance modularTransferData_coverAllLevel_proj_isIso :
    IsIso (modularTransferData B five_le_p baseModel baseModel_isICM baseTower coverModel_proEtale coverModel_isICM).coverAllLevel.proj := by
  change IsIso (𝟙 _)
  infer_instance

/-- The target integral model stored by the canonical modular transfer carrier
is genuinely unramified at `p`: it is smooth, has reductive geometric fibres,
and has the represented target as its generic fibre.  Unlike the separate
hyperspecial-level equality, this certificate is stated at the exact dependent
`targetIntegralModel` field consumed downstream. -/
theorem modularTransferData_target_isUnramifiedAtP :
    (modularTransferData B five_le_p baseModel
      baseModel_isICM baseTower coverModel_proEtale
      coverModel_isICM).targetIntegralModel.IsUnramified :=
  (modularTransferData B five_le_p baseModel
    baseModel_isICM baseTower coverModel_proEtale
    coverModel_isICM).targetIntegralModel_isUnramifiedAtP

theorem modularTransferData_targetAwayFromPLevel :
    (modularTransferData B five_le_p baseModel
      baseModel_isICM baseTower coverModel_proEtale
      coverModel_isICM).targetAwayFromPLevel =
        modularTargetAwayFromPLevel p hp five_le_p := by
  rfl

theorem modularTransferData_targetFiniteAdelicLevel :
    (modularTransferData B five_le_p baseModel
      baseModel_isICM baseTower coverModel_proEtale
      coverModel_isICM).targetFiniteAdelicLevel =
        modularTargetFiniteAdelicLevel p hp five_le_p := by
  rfl

/-- Assemble the twelve proved modular M1 clauses at the exact objects sent
down the Target-M spine.  The only anti-vacuity inputs left are a nonconstant
base tower and nontriviality of the constructed Va3 transfer; the full Va3
source package remains explicit and is not repackaged as a conclusion. -/
noncomputable def modularHonestM1Witness
    (sourceData :
      Va3EffectiveGaloisComponentDescent.Va3Lemma623SourceData
        (modularTransferData B five_le_p baseModel
          baseModel_isICM baseTower coverModel_proEtale coverModel_isICM))
    (tower_nonconstant :
      (modularTransferData B five_le_p baseModel
        baseModel_isICM baseTower coverModel_proEtale coverModel_isICM).baseTower.IsNonconstant)
    (transfer_nontrivial : sourceData.HasNontrivialTransfer) :
    HonestM1Witness p hp
      (ActualShimuraDatum.ofCorrected
        (modularTransferData B five_le_p baseModel
          baseModel_isICM baseTower coverModel_proEtale coverModel_isICM).hodgeCover)
      StandardModularGoodEmbedding.rankTwoBoundary B where
  input := ActualTargetMSpineInput.ofCorrected _ sourceData
  positiveDimension := modularPositiveDimension p hp
  nonemptyRootSystem := modularNonemptyRootSystem
  symplecticRepresentation_nontrivial :=
    modularSymplecticRepresentation_nontrivial p hp
  coverPAdicLevel_isCompactOpen :=
    @modularCoverPAdicLevel_isCompactOpen p ⟨hp⟩
  adjointPAdicLevel_isCompactOpen :=
    @modularAdjointPAdicLevel_isCompactOpen p ⟨hp⟩
  targetPAdicLevel_isCompactOpen :=
    @modularTargetPAdicLevel_isCompactOpen p ⟨hp⟩
  coverAwayFromPLevel_isCompactOpen :=
    modularCoverAwayFromPLevel_isCompactOpen p hp five_le_p
  adjointAwayFromPLevel_isCompactOpen :=
    modularAdjointAwayFromPLevel_isCompactOpen p hp five_le_p
  targetAwayFromPLevel_isCompactOpen :=
    by
      rw [ActualTargetMSpineInput.ofCorrected_data,
        modularTransferData_targetAwayFromPLevel]
      exact modularTargetAwayFromPLevel_isCompactOpen p hp five_le_p
  coverFiniteAdelicLevel_isCompactOpen :=
    modularCoverFiniteAdelicLevel_isCompactOpen p hp five_le_p
  adjointFiniteAdelicLevel_isCompactOpen :=
    modularAdjointFiniteAdelicLevel_isCompactOpen p hp five_le_p
  targetFiniteAdelicLevel_isCompactOpen :=
    by
      rw [ActualTargetMSpineInput.ofCorrected_data,
        modularTransferData_targetFiniteAdelicLevel]
      exact modularTargetFiniteAdelicLevel_isCompactOpen p hp five_le_p
  tower_nonconstant := tower_nonconstant
  transfer_nontrivial := transfer_nontrivial

/-! ## The focused modular producer of Va3 6.2.3's source package -/

/-- **The focused modular producer of Va3 Lemma 6.2.3's source data at the
exact production transfer datum.**

Three of the seventeen source fields are no longer arguments: the
reflex-generated finite Galois base `E`, the restriction clause `hrestrict`,
and Va3's standing hypothesis `hp2 : p ≠ 2`.  Applying this producer to the
remaining fourteen fields yields the source package consumed by
`modularHonestM1Witness`. -/
noncomputable def modularVa3SourceDataProducer :=
  StandardModularVa3SourceFields.modularVa3Lemma623SourceData
    (modularTransferData B five_le_p baseModel
      baseModel_isICM baseTower coverModel_proEtale coverModel_isICM)
    five_le_p

/-! ## The `E` field of Va3's source data at the production index -/

/-- **Va3 6.2.3's reflex-generated finite Galois base, at the exact
production transfer datum.**

Va3 takes the Galois extension of `Spec(E(G₂,X₂)_(p))` generated by
`Spec(E(G₁,X₁)_(p))`.  All modular reflex fields are the computed field `ℚ`,
the target prime is the base prime and the reflex-prime localization map is an
isomorphism, so that extension is the target reflex base itself.  This is the
field `E` of `Va3Lemma623SourceData` at the exact index consumed there; it
depends on no caller-selected generic or integral model, only on the fixed
modular reflex prime.  It is not a component-splitting base, and no
`Va3GenericComponentComparison` is asserted here. -/
noncomputable def modularVa3ReflexGaloisBase :
    Va3FiniteGaloisBase
      (modularTransferData B five_le_p baseModel
        baseModel_isICM baseTower coverModel_proEtale
        coverModel_isICM).targetPrime.localRing :=
  StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase _

/-- The production Galois base is the identity cover, as Va3's construction
demands when the source and target reflex fields coincide. -/
theorem modularVa3ReflexGaloisBase_baseMap :
    (modularVa3ReflexGaloisBase B five_le_p
        baseModel baseModel_isICM baseTower coverModel_proEtale
        coverModel_isICM).base.baseMap =
      𝟙 (ICMGeometry.baseScheme
        (modularTransferData B five_le_p
          baseModel baseModel_isICM baseTower coverModel_proEtale
          coverModel_isICM).targetPrime.localRing) := rfl

/-! ## Va3's geometric comparison base `K₀` at the production index -/

/-- The production transfer datum carries the fixed modular reflex prime. -/
theorem modularTransferData_basePrime :
    (modularTransferData B five_le_p baseModel
        baseModel_isICM baseTower coverModel_proEtale
        coverModel_isICM).basePrime = basePrime p hp := rfl

/-- **Va3 6.2.3's geometric comparison base `K₀`, at the exact production
transfer datum.**

This is the *other* base of Va3 6.2.3: `K₀ = W(𝔽)[1/p]` (Va3, line 664), at
which the source compares connected components and invokes geometric
connectedness, as opposed to the reflex-generated finite Galois base `E`
above, which carries the Galois-descent datum.  It is constructed at the exact
index `D.targetPrime.localRing = (targetReflexGaloisBase D).extensionRing`, at
which the field `comparisonBase` of `Va3GenericComponentComparison` is
consumed, and depends on no caller-selected generic or integral model.

At the modular indices `E` is the identity cover while `K₀` contains the
cyclotomic component field `ℚ(ζ₃)` for `p ≠ 3`; the two are not identified.
No component comparison and no geometric-connectedness clause about a modular
scheme is asserted here. -/
noncomputable def modularVa3GeometricComparisonBase :
    Va3GeometricComparisonBase
      (modularTransferData B five_le_p baseModel
        baseModel_isICM baseTower coverModel_proEtale
        coverModel_isICM).targetPrime.localRing :=
  letI : Fact p.Prime := ⟨hp⟩
  StandardModularVa3ComparisonBase.targetComparisonBase _
    (modularTransferData_basePrime B five_le_p
      baseModel baseModel_isICM baseTower coverModel_proEtale coverModel_isICM)

/-- The production geometric comparison base is Va3's field `K₀`, the fraction
field of the Witt ring of an algebraically closed field of characteristic
`p`. -/
theorem modularVa3GeometricComparisonBase_K0 :
    letI : Fact p.Prime := ⟨hp⟩
    (modularVa3GeometricComparisonBase B five_le_p
        baseModel baseModel_isICM baseTower coverModel_proEtale
        coverModel_isICM).K0 =
      StandardModularVa3ComparisonBase.wittFractionField p := rfl

/-! ## Va3 6.2.3's generic component comparison at the production index -/

/-- **Va3 Lemma 6.2.3's generic component comparison, at the exact production
transfer datum.**

Informal source: `Va3_src/Va3_2003.tex`, Lemma 6.2.3, line 4712 — the paragraph
in which a connected component `C` of the target Shimura variety is chosen over
the target reflex field, extended to the reflex-generated finite Galois base,
matched with a connected component on the auxiliary Hodge-cover side, and
compared over `K₀`; equivalently the component step in the proof of
`prop:tame-going-up` (§8.1 of `Vasiu_integral_models_streamlined.tex`).

This is the field `C` of `Va3Lemma623SourceData`, constructed — not assumed —
at the exact index consumed there, from the modular objects already proved in
this repository:

* the reflex-generated finite Galois base `E` is
  `modularVa3ReflexGaloisBase`, the identity cover at the modular indices;
* the geometric comparison base is `modularVa3GeometricComparisonBase`, Va3's
  own `K₀ = Frac(W(𝔽̄_p))`;
* the selected component over the Galois base, its identification with the
  scalar extension of `C`, the comparison, and the `K₀`-level
  geometric-connectedness clause are all derived by
  `Va3GenericComponentComparison.ofGeometricallyConnectedOfIsIso`.

Exactly three inputs remain, and all three concern the *caller-selected*
model-geometry boundary `B` rather than any modular-curve theorem: the chosen
component of `B`'s target generic Shimura variety, its geometric connectedness
over the generic base, and the fact that the base-changed finite Shimura
morphism of `B` is an isomorphism.  That the first of them cannot be supplied
uniformly in `B` is proved in
`StandardModularComponentComparisonObstruction.not_forall_exists_component`; the
componentwise geometric-connectedness statement that Va3 actually uses is
available for the fixed level-three modular object at `K₀` in
`StandardModularVa3ComparisonBase.geometricallyConnected_component_levelThreeBase_K0`. -/
noncomputable def modularVa3GenericComponentComparison
    (C : SchemeConnectedComponent
      (modularTransferData B five_le_p baseModel
        baseModel_isICM baseTower coverModel_proEtale
        coverModel_isICM).targetGenericShimuraVariety.carrier)
    (hC : geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (C.inclusion ≫
        (modularTransferData B five_le_p baseModel
          baseModel_isICM baseTower coverModel_proEtale
          coverModel_isICM).targetGenericShimuraVariety.structureMorphism))
    [IsIso (modularVa3ReflexGaloisBase B five_le_p
      baseModel baseModel_isICM baseTower coverModel_proEtale
      coverModel_isICM).genericComparisonOverExtension] :
    Va3GenericComponentComparison
      (modularTransferData B five_le_p baseModel
        baseModel_isICM baseTower coverModel_proEtale coverModel_isICM)
      (modularVa3ReflexGaloisBase B five_le_p
        baseModel baseModel_isICM baseTower coverModel_proEtale
        coverModel_isICM) :=
  Va3GenericComponentComparison.ofGeometricallyConnectedOfIsIso _ C hC
    (modularVa3GeometricComparisonBase B five_le_p
      baseModel baseModel_isICM baseTower coverModel_proEtale coverModel_isICM)

/-- The comparison base of the constructed component comparison is Va3's own
`K₀ = Frac(W(𝔽̄_p))`, not the fraction field of the reflex-generated Galois
base `E`. -/
theorem modularVa3GenericComponentComparison_comparisonBase
    (C : SchemeConnectedComponent
      (modularTransferData B five_le_p baseModel
        baseModel_isICM baseTower coverModel_proEtale
        coverModel_isICM).targetGenericShimuraVariety.carrier)
    (hC : geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (C.inclusion ≫
        (modularTransferData B five_le_p baseModel
          baseModel_isICM baseTower coverModel_proEtale
          coverModel_isICM).targetGenericShimuraVariety.structureMorphism))
    [IsIso (modularVa3ReflexGaloisBase B five_le_p
      baseModel baseModel_isICM baseTower coverModel_proEtale
      coverModel_isICM).genericComparisonOverExtension] :
    letI : Fact p.Prime := ⟨hp⟩
    (modularVa3GenericComponentComparison B five_le_p
        baseModel baseModel_isICM baseTower coverModel_proEtale coverModel_isICM
        C hC).comparisonBase.K0 =
      StandardModularVa3ComparisonBase.wittFractionField p := rfl

/-! ## The production at the fixed modular boundary

The three model-geometry inputs `B`, `baseModel` and `baseModel_isICM` are no
longer caller data.  The boundary is the fixed modular one of
`StandardModularFixedModelBoundary`, whose generic Shimura variety at the
modular reflex prime is the fixed rational fine level-three modular scheme; the
base integral model is the actual integral fine level-three model over
`Spec O_(v)`; and its integral-canonical-model property is a theorem there,
resting only on the narrow extension property at the smooth test class
([Va3, 3.2.3 3)] read at one finite level) stated at the already fixed morphism.  Compare
`StandardModularBaseModelObstruction.not_forall_exists_baseModel`, which shows
that this replacement is impossible while the boundary is a parameter. -/

/-- The base integral canonical model at the fixed modular boundary, at the
exact production index `H^ad K^p(3)`. -/
theorem fixedModularBaseModel_isICM (five_le_p : 5 ≤ p)
    (hEP : StandardModularIntegralLevelThreeProduction.Va3LevelThreeExtensionProperty p hp
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)) :
    (StandardModularFixedModelBoundary.modularModelGeometryBoundary p hp).IsIntegralCanonicalModel
      ModularCurveShimura.adjointGroup
      (modularAdjointFiniteAdelicLevel p hp five_le_p)
      (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp)
      (StandardModularIntegralLevelThreeProduction.modularIntegralLevelThreeModel p hp) :=
  StandardModularFixedModelBoundary.modularIntegralLevelThreeModel_isICM p hp five_le_p _ _ _ hEP

/-- **The finite-level tower at the fixed modular boundary is constructed, not
assumed.**

It is the two-level component tower of
`RequestProject/Vasiu/StandardModularLevelThreeComponentTower.lean` over the
fixed integral fine level-three modular model: its upper level is the integral
cyclotomic base `Spec O_(v)[ζ₃]`, reached by the actual `μ₃`-pairing map
`ζ = B/(B + C)` of the universal level-three basis, and its lower level is the
arithmetic base `Spec O_(v)`; the transition between them is the actual finite
étale surjective cyclotomic spectrum map. -/
noncomputable def fixedModularBaseTower (five_le_p : 5 ≤ p) :
    FiniteLevelTower (basePrime p hp).localRing
      (StandardModularIntegralLevelThreeProduction.modularIntegralLevelThreeModel p hp) :=
  StandardModularLevelThreeComponentTower.tower p hp five_le_p

/-- **The constructed tower is genuinely nonconstant**, so the anti-vacuity
clause `FiniteLevelTower.IsNonconstant` of the Target-M spine is a theorem at
the fixed modular boundary. -/
theorem fixedModularBaseTower_isNonconstant (five_le_p : 5 ≤ p) :
    (fixedModularBaseTower (p := p) (hp := hp) five_le_p).IsNonconstant :=
  StandardModularLevelThreeComponentTower.tower_isNonconstant p hp five_le_p

/-- **The canonical modular transfer carrier at the fixed modular boundary.**

Its arguments no longer include a model-geometry boundary, a base integral
model, or an integral-canonical-model hypothesis about a caller-chosen scheme:
the only base-side input is the classical extension property of the fine
level-three modular curve, stated at the fixed morphism.  The finite-level
tower is no longer an argument either: it is the constructed component tower
`fixedModularBaseTower`, and Va3 6.1.2's two deep cover clauses at the
internally constructed cover normalization are no longer arguments either: they
are the theorems
`StandardModularCoverNormalizationTrivial.coverNormalizationMorphism_isVasiuProEtaleCover`
and `StandardModularCoverNormalizationTrivial.coverNormalizationModel_isICM`,
proved from the normality of the integral fine level-three model in its own
generic fibre.  The single remaining input is the smooth-test-class extension
property of the fine level-three modular curve ([Va3, 3.2.3 3)] read at one
finite level), stated at the fixed morphism.

**Not source-faithful; superseded.**  That single remaining input is *refuted*
by `StandardModularLevelThreeNoExtensionProperty.not_va3LevelThreeExtensionProperty`:
the extension property of [Va3, 3.2.3 3), 6)] is a property of the full
prime-to-`p` object, not of one finite level, so this constructor treats
`Y(3)` as something it is not and can never be applied.  The guard
`StandardModularHeckeProduction.not_nonempty_fixedModularProduction` records
that.  The source-faithful replacement is
`StandardModularHeckeProduction.heckeModularTransferData`, built from the
prime-to-`p` Hecke-equivariant integral canonical model
`StandardModularHeckePrimeToPModel.ModularPrimeToPICM`, in which `Y(3)` occurs
only as the compact-open quotient `𝓜/H^p(3)`.  This declaration and everything
below that consumes `hEP` are retained as finite-level mathematics and as
regressions. -/
noncomputable def fixedModularTransferData (five_le_p : 5 ≤ p)
    (hEP : StandardModularIntegralLevelThreeProduction.Va3LevelThreeExtensionProperty p hp
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)) :
    CorrectedPreabelianTransferData p hp boundary
      StandardModularGoodEmbedding.rankTwoBoundary
      (StandardModularFixedModelBoundary.modularModelGeometryBoundary p hp) :=
  modularTransferData
    (StandardModularFixedModelBoundary.modularModelGeometryBoundary p hp)
    five_le_p
    (StandardModularIntegralLevelThreeProduction.modularIntegralLevelThreeModel p hp)
    (fixedModularBaseModel_isICM five_le_p hEP)
    (fixedModularBaseTower five_le_p)
    (StandardModularCoverNormalizationTrivial.coverNormalizationMorphism_isVasiuProEtaleCover
      five_le_p (fixedModularBaseModel_isICM five_le_p hEP))
    (StandardModularCoverNormalizationTrivial.coverNormalizationModel_isICM
      five_le_p (fixedModularBaseModel_isICM five_le_p hEP) _ _ _)

/-- The all-level cover of this finite-level transfer datum is the identity (iteration 4, T2b):
the modular productions supply no genuine all-level object yet. -/
instance fixedModularTransferData_coverAllLevel_proj_isIso {five_le_p : 5 ≤ p}
    {hEP : StandardModularIntegralLevelThreeProduction.Va3LevelThreeExtensionProperty p hp
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)} :
    IsIso (fixedModularTransferData five_le_p hEP).coverAllLevel.proj := by
  change IsIso (𝟙 _)
  infer_instance

/-- The old finite-level extension property of the fixed modular base model, from the
level-three hypothesis `hEP` (iteration 4: the transfer data no longer carries it). -/
theorem fixedModularTransferData_baseEP (five_le_p : 5 ≤ p)
    (hEP : StandardModularIntegralLevelThreeProduction.Va3LevelThreeExtensionProperty p hp
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)) :
    (fixedModularTransferData five_le_p hEP).BaseFiniteLevelEP :=
  (StandardModularFixedModelBoundary.modularModelGeometryBoundary p hp).icm_extensionProperty
    (fixedModularBaseModel_isICM five_le_p hEP)

/-- The old finite-level extension property of the fixed modular cover model. -/
theorem fixedModularTransferData_coverEP (five_le_p : 5 ≤ p)
    (hEP : StandardModularIntegralLevelThreeProduction.Va3LevelThreeExtensionProperty p hp
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)) :
    (fixedModularTransferData five_le_p hEP).CoverFiniteLevelEP :=
  (StandardModularFixedModelBoundary.modularModelGeometryBoundary p hp).icm_extensionProperty
    (StandardModularCoverNormalizationTrivial.coverNormalizationModel_isICM
      five_le_p (fixedModularBaseModel_isICM five_le_p hEP) _ _ _)

/-- **The anti-vacuity clause `FiniteLevelTower.IsNonconstant` is a theorem at
the fixed modular boundary**: the tower carried by the fixed transfer datum is
the constructed component tower, whose cyclotomic transition is not an
isomorphism.  This discharges the `tower_nonconstant` input of
`modularHonestM1Witness` there. -/
theorem fixedModularTransferData_baseTower_isNonconstant (five_le_p : 5 ≤ p)
    (hEP : StandardModularIntegralLevelThreeProduction.Va3LevelThreeExtensionProperty p hp
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)) :
    (fixedModularTransferData five_le_p hEP).baseTower.IsNonconstant :=
  fixedModularBaseTower_isNonconstant five_le_p

/-- **Va3's generic comparison morphism over the reflex-generated Galois base
is an isomorphism at the fixed modular boundary.**

`Va3FiniteGaloisBase.genericComparisonOverExtension` is the base change to the
finite Galois field of the generic Shimura morphism supplied by Deligne
functoriality.  At the fixed modular boundary that functoriality morphism is an
isomorphism, because the two compared modular Shimura quadruples have the same
reflex prime, so its base change is one too.  This discharges, for every
transfer datum over the fixed boundary, the `IsIso` instance required by
`modularVa3GenericComponentComparison`. -/
theorem genericComparisonOverExtension_isIso_of_fixedBoundary
    {D : CorrectedPreabelianTransferData p hp boundary
      StandardModularGoodEmbedding.rankTwoBoundary
      (StandardModularFixedModelBoundary.modularModelGeometryBoundary p hp)}
    (E : Va3FiniteGaloisBase D.targetPrime.localRing) :
    IsIso E.genericComparisonOverExtension := by
  haveI : IsIso D.targetToCoverGenericFunctoriality.hom :=
    StandardModularFixedModelBoundary.modularModelGeometryBoundary_functoriality_hom_isIso
      p hp D.targetToCoverFiniteMap
  exact StandardModularFixedModelBoundary.isIso_pullbackLift_of_isIso _
    D.targetToCoverGenericFunctoriality.commutes

/-! ## Va3 6.2.3's component comparison at the fixed boundary -/

/-- The fixed-boundary transfer carrier still carries the fixed modular reflex
prime. -/
theorem fixedModularTransferData_basePrime (five_le_p : 5 ≤ p)
    (hEP : StandardModularIntegralLevelThreeProduction.Va3LevelThreeExtensionProperty p hp
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)) :
    (fixedModularTransferData five_le_p hEP).basePrime = basePrime p hp := rfl

/-- **Va3 Lemma 6.2.3's generic component comparison at the fixed modular
boundary.**

Compared with `modularVa3GenericComponentComparison`, two of the three inputs
are gone: no model-geometry boundary is chosen, and the isomorphy of the
generic comparison over the reflex-generated Galois base is now the theorem
`genericComparisonOverExtension_isIso_of_fixedBoundary`.  What remains is
exactly Va3's own choice of a connected component of the target generic Shimura
variety — here the fixed fine level-three modular scheme — together with its
geometric connectedness over the generic base. -/
noncomputable def fixedModularVa3GenericComponentComparison (five_le_p : 5 ≤ p)
    (hEP : StandardModularIntegralLevelThreeProduction.Va3LevelThreeExtensionProperty p hp
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass _))

    (C : SchemeConnectedComponent
      (fixedModularTransferData five_le_p hEP).targetGenericShimuraVariety.carrier)
    (hC : geometrically (fun Z : Scheme.{0} => ConnectedSpace Z)
      (C.inclusion ≫
        (fixedModularTransferData five_le_p hEP).targetGenericShimuraVariety.structureMorphism)) :
    Va3GenericComponentComparison
      (fixedModularTransferData five_le_p hEP)
      (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase
        (fixedModularTransferData five_le_p hEP)) :=
  letI : Fact p.Prime := ⟨hp⟩
  haveI := genericComparisonOverExtension_isIso_of_fixedBoundary
    (StandardModularVa3ReflexGaloisBase.targetReflexGaloisBase
      (fixedModularTransferData five_le_p hEP))
  Va3GenericComponentComparison.ofGeometricallyConnectedOfIsIso _ C hC
    (StandardModularVa3ComparisonBase.targetComparisonBase _
      (fixedModularTransferData_basePrime five_le_p hEP))


/-- **The focused Va3 6.2.3 source-data producer at the fixed modular
boundary**, with the healthy-base-change package `A` supplied internally in
addition to `E`, `hrestrict` and `hp2`: four of Va3's seventeen fields are
theorems at the production index. -/
noncomputable def fixedModularVa3SourceDataProducer (five_le_p : 5 ≤ p)
    (hEP : StandardModularIntegralLevelThreeProduction.Va3LevelThreeExtensionProperty p hp
      (ICMGeometry.HealthyRegularTestClass.smoothTestClass _)) :=
  StandardModularVa3SourceExtensionData.fixedModularVa3Lemma623SourceData
    (fixedModularTransferData five_le_p hEP) five_le_p
    (fixedModularTransferData_baseEP five_le_p hEP)

end M1Production
end VasiuICM
