import RequestProject.Conditional.CorrectedPreabelianTransferBase

open CategoryTheory AlgebraicGeometry

namespace VasiuICM

universe v

variable {S : ShimuraDatumBoundary.{v}} {B : ModelGeometryBoundary S}
  {I : CanonicalModelComplexIndex S}

/-- Transport the same algebraic uniformization along an equality of levels.
This does not choose a replacement equivalence from an action square. -/
noncomputable def CanonicalModelAlgebraicUniformization.transportLevel
    (C : CanonicalModelAlgebraicUniformization B I)
    (H : FiniteAdelicLevel I.group) (h : H = I.level) :
    CanonicalModelAlgebraicUniformization B { I with level := H } := by
  subst H
  exact C

@[simp] theorem CanonicalModelAlgebraicUniformization.transportLevel_basePoint
    (C : CanonicalModelAlgebraicUniformization B I)
    (H : FiniteAdelicLevel I.group) (h : H = I.level) :
    (C.transportLevel H h).uniformization.basePoint = C.uniformization.basePoint := by
  subst H
  rfl

/-- Equality-only packaging. The point square is still an explicit premise;
the concrete Hecke construction must prove it for the transported original C. -/
noncomputable def CanonicalModelHeckeEquivariance.ofLevelEquality
    (C : CanonicalModelAlgebraicUniformization B I)
    (g : I.group.Points RationalFiniteAdeleRing)
    (h : I.level.conjugate g = I.level)
    (f : (B.genericShimuraVariety I.group I.level I.datum
      (S.reflexField I.datum) I.reflexPrime).carrier ⟶
      (B.genericShimuraVariety I.group (I.level.conjugate g) I.datum
        (S.reflexField I.datum) I.reflexPrime).carrier)
    (hf : f ≫ (B.genericShimuraVariety I.group (I.level.conjugate g) I.datum
        (S.reflexField I.datum) I.reflexPrime).structureMorphism =
      (B.genericShimuraVariety I.group I.level I.datum
        (S.reflexField I.datum) I.reflexPrime).structureMorphism)
    (hsquare : ∀ q,
      (C.transportLevel (I.level.conjugate g) h).uniformization.equiv
          (adelicDoubleQuotientRightTranslate I.group I.hodgeDomain I.level g q) =
        C.transportLevel_basePoint (I.level.conjugate g) h ▸
          GenericShimuraVariety.ComplexPointsOver.map f hf (C.uniformization.equiv q)) :
    CanonicalModelHeckeEquivariance B I C g where
  conjugateUniformization := C.transportLevel (I.level.conjugate g) h
  heckeMap := f
  heckeMap_over_base := hf
  basePoint_eq := C.transportLevel_basePoint (I.level.conjugate g) h
  equivariant := hsquare

#print axioms CanonicalModelAlgebraicUniformization.transportLevel
#print axioms CanonicalModelAlgebraicUniformization.transportLevel_basePoint
#print axioms CanonicalModelHeckeEquivariance.ofLevelEquality

end VasiuICM
