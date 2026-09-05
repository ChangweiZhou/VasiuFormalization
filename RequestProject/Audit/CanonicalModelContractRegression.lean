import RequestProject.Conditional.CorrectedPreabelianTransferSourceData
import RequestProject.Concrete.AffineGroupMorphismProperties
import RequestProject.Vasiu.ModularCurveHodgeNonScalar
import RequestProject.Vasiu.ModularCurveCMSpecialReflexField
import RequestProject.Vasiu.StandardModularCanonicalModelSpecialPairs

/-!
# Regression for the retired fixed-point reciprocity contract

The following declarations reproduce the invalid contract at 4e159af, solely
inside this test namespace. No production module may import this file.
The old comments are preserved as evidence of the incorrect specification,
not as current mathematical claims. An uninhabited certificate is not an
inconsistency in Lean.

The final checks also retain the genuine centralizer Hodge lift, rejection of
identity/scalar images, the coefficient field of the actual standard CM
cocharacter, and the positive represented standard CM pair. They do not
assert that global Artin reciprocity has been formalized.
-/
namespace VasiuICM
namespace CanonicalModelContractRegression
universe v
variable {S : ShimuraDatumBoundary.{v}}

/-- A represented special pair at an exact canonical-model index.  The pair
contains an actual rational torus embedded in the indexed group and an actual
point of the indexed Hodge domain fixed by every rational point of that
torus.  Thus neither the ambient group nor the special Hodge point can be
chosen independently of the `CanonicalModelComplexIndex`. -/
structure CanonicalModelSpecialPair (I : CanonicalModelComplexIndex S) where
  torus : AffineGroupHopf.{0, v} ℚ
  embedding : AffineGroupHopf.Hom torus I.group
  embedding_points_injective : ∀ (A : Type v) [CommRing A] [Algebra ℚ A],
    Function.Injective (AffineGroupHopf.Hom.pointsMap (A := A) embedding)
  hodgePoint : I.hodgeDomain.carrier
  hodgePoint_fixed : ∀ t : torus.Points ℚ,
    (AffineGroupHopf.Hom.pointsMap (A := ℚ) embedding t) • hodgePoint = hodgePoint

/-- The point `[h,a]` of the represented adelic double quotient determined
by a represented special pair and a finite-adelic coordinate `a`. -/
noncomputable def CanonicalModelSpecialPair.quotientPoint
    {I : CanonicalModelComplexIndex S} (P : CanonicalModelSpecialPair I)
    (a : I.group.Points RationalFiniteAdeleRing) :
    AdelicDoubleQuotient I.group I.hodgeDomain I.level :=
  Quotient.mk _ (P.hodgePoint, a)

/-- An embedded rational point of the special torus does not change the
represented special point: it fixes the Hodge coordinate and its scalar
extension is absorbed by the left `G(ℚ)`-quotient.  This is the quotient-level
rational invariance needed for reflex reciprocity. -/
theorem CanonicalModelSpecialPair.quotientPoint_rational_torus
    {I : CanonicalModelComplexIndex S} (P : CanonicalModelSpecialPair I)
    (t : P.torus.Points ℚ) (a : I.group.Points RationalFiniteAdeleRing) :
    P.quotientPoint a =
      P.quotientPoint
        (rationalPointToFiniteAdele I.group
          (AffineGroupHopf.Hom.pointsMap P.embedding t) * a) := by
  apply Quotient.sound
  refine ⟨AffineGroupHopf.Hom.pointsMap P.embedding t, 1, ?_, ?_⟩
  · exact (P.hodgePoint_fixed t).symm
  · simp

/-- Reflex reciprocity for one represented special pair.  The reciprocity map
lands in the finite-adelic points of the pair's actual torus; its image in the
indexed ambient group therefore comes from `P.embedding`, rather than from a
caller-selected action on the quotient.  The law compares that exact right
translation with the algebraic Galois action transported from complex scheme
points by the indexed uniformization. -/
structure CanonicalModelSpecialPairReciprocity
    (B : ModelGeometryBoundary S) (I : CanonicalModelComplexIndex S)
    (C : CanonicalModelAlgebraicUniformization B I)
    (P : CanonicalModelSpecialPair I) where
  reflexReciprocity :
    ComplexGaloisAtBasePoint C.uniformization.basePoint →*
      P.torus.Points RationalFiniteAdeleRing
  law : ∀ (σ : ComplexGaloisAtBasePoint C.uniformization.basePoint)
      (a : I.group.Points RationalFiniteAdeleRing),
    (C.uniformization.galoisAction).smul σ (P.quotientPoint a) =
      P.quotientPoint
        (a * AffineGroupHopf.Hom.pointsMap P.embedding (reflexReciprocity σ))

/-- The all-special-pair reciprocity obligation at one exact complex index.
It quantifies over every represented special pair for the indexed group,
datum, level, and Hodge domain; a single chosen CM point cannot discharge it. -/
structure CanonicalModelAllSpecialPairReciprocity
    (B : ModelGeometryBoundary S) (I : CanonicalModelComplexIndex S)
    (C : CanonicalModelAlgebraicUniformization B I) where
  atPair : (P : CanonicalModelSpecialPair I) →
    CanonicalModelSpecialPairReciprocity B I C P

/-- The canonical-model Galois action satisfies reflex reciprocity at every
represented special pair and every finite-adelic coordinate. -/
theorem CanonicalModelAllSpecialPairReciprocity.galois_specialPoint
    {B : ModelGeometryBoundary S} {I : CanonicalModelComplexIndex S}
    {C : CanonicalModelAlgebraicUniformization B I}
    (R : CanonicalModelAllSpecialPairReciprocity B I C)
    (P : CanonicalModelSpecialPair I)
    (σ : ComplexGaloisAtBasePoint C.uniformization.basePoint)
    (a : I.group.Points RationalFiniteAdeleRing) :
    (C.uniformization.galoisAction).smul σ (P.quotientPoint a) =
      P.quotientPoint
        (a * AffineGroupHopf.Hom.pointsMap P.embedding
          ((R.atPair P).reflexReciprocity σ)) :=
  (R.atPair P).law σ a


open AffineGroupHopf
variable (I : CanonicalModelComplexIndex S)

noncomputable def badPair (h : I.hodgeDomain.carrier) : CanonicalModelSpecialPair I where
  torus := (ClosedSubgroup.trivialSubgroup I.group).toAffineGroup
  embedding := (ClosedSubgroup.trivialSubgroup I.group).inclusion
  embedding_points_injective := ClosedSubgroup.inclusion_pointsMap_injective _
  hodgePoint := h
  hodgePoint_fixed := by
    intro t
    have ht := (ClosedSubgroup.mem_trivialSubgroup_points_iff
      (Hom.pointsMap (ClosedSubgroup.trivialSubgroup I.group).inclusion t)).mp ⟨t, rfl⟩
    rw [ht]
    exact one_smul _ _

theorem badLaw_forces_fixed
    {B : ModelGeometryBoundary S} {C : CanonicalModelAlgebraicUniformization B I}
    (R : CanonicalModelAllSpecialPairReciprocity B I C)
    (h : I.hodgeDomain.carrier)
    (σ : ComplexGaloisAtBasePoint C.uniformization.basePoint)
    (a : I.group.Points RationalFiniteAdeleRing) :
    C.uniformization.galoisAction.smul σ ((badPair I h).quotientPoint a) =
      (badPair I h).quotientPoint a := by
  have ht := (ClosedSubgroup.mem_trivialSubgroup_points_iff
    (Hom.pointsMap (ClosedSubgroup.trivialSubgroup I.group).inclusion
      ((R.atPair (badPair I h)).reflexReciprocity σ))).mp
      ⟨(R.atPair (badPair I h)).reflexReciprocity σ, rfl⟩
  have hl := R.galois_specialPoint (badPair I h) σ a
  change C.uniformization.galoisAction.smul σ ((badPair I h).quotientPoint a) =
    (badPair I h).quotientPoint (a * _) at hl
  change Hom.pointsMap (badPair I h).embedding
    ((R.atPair (badPair I h)).reflexReciprocity σ) = 1 at ht
  rw [ht, mul_one] at hl
  exact hl

/-- The defect affects every quotient point, not just a selected CM point. -/
theorem badLaw_forces_trivialAction
    {B : ModelGeometryBoundary S} {C : CanonicalModelAlgebraicUniformization B I}
    (R : CanonicalModelAllSpecialPairReciprocity B I C)
    (σ : ComplexGaloisAtBasePoint C.uniformization.basePoint)
    (q : AdelicDoubleQuotient I.group I.hodgeDomain I.level) :
    C.uniformization.galoisAction.smul σ q = q := by
  refine Quotient.inductionOn q ?_
  rintro ⟨h, a⟩
  exact badLaw_forces_fixed I R h σ a

/-- Left reciprocity factors commute with right Hecke translation at the
coordinate level. This is a convention check, not an Artin reciprocity law. -/
theorem leftFactor_rightHecke
    (r a g : I.group.Points RationalFiniteAdeleRing) :
    r * (a * g) = (r * a) * g :=
  (mul_assoc r a g).symm

#print axioms badLaw_forces_trivialAction
#print axioms leftFactor_rightHecke
#print axioms ModularCurveSpecialCentralizer.hodgeToRealCentralizer
#print axioms ModularCurveSpecialCentralizer.hodgeToRealCentralizer_comp
#print axioms ModularCurveSpecialCentralizer.no_hodgeFactor_through_scalar_image
#print axioms ModularCurveSpecialCentralizer.no_hodgeFactor_through_identitySubgroup
#print axioms DeligneComplexSplitting.actualHodge_coefficients_minimal
#print axioms DeligneComplexSplitting.specialCocharacter_stabilizer
#print axioms DeligneComplexSplitting.standardCMGaloisEquiv
#print axioms DeligneComplexSplitting.specialCocharacterField_ne_rational
#print axioms CMDirectTorusSplit.rationalTorusComplexSplitting
#print axioms StandardModularCanonicalModel.standardCMRepresentedSpecialPair
#print axioms ModularCurveCMReciprocity.leftReciprocity_rightHecke
end CanonicalModelContractRegression
end VasiuICM
