import RequestProject.Vasiu.CanonicalModelHeckeLevelEqualityTransport

open CategoryTheory AlgebraicGeometry

namespace VasiuICM
universe v
variable {S : ShimuraDatumBoundary.{v}} {B : ModelGeometryBoundary S}
  {I : CanonicalModelComplexIndex S}

noncomputable def canonicalModelTransportSelfMap
    (H : FiniteAdelicLevel I.group) (h : H = I.level)
    (f : (B.genericShimuraVariety I.group I.level I.datum
      (S.reflexField I.datum) I.reflexPrime).carrier ⟶
      (B.genericShimuraVariety I.group I.level I.datum
        (S.reflexField I.datum) I.reflexPrime).carrier) :
    (B.genericShimuraVariety I.group I.level I.datum
      (S.reflexField I.datum) I.reflexPrime).carrier ⟶
      (B.genericShimuraVariety I.group H I.datum
        (S.reflexField I.datum) I.reflexPrime).carrier := by
  subst H
  exact f

theorem canonicalModelTransportSelfMap_over
    (H : FiniteAdelicLevel I.group) (h : H = I.level)
    (f : (B.genericShimuraVariety I.group I.level I.datum
      (S.reflexField I.datum) I.reflexPrime).carrier ⟶
      (B.genericShimuraVariety I.group I.level I.datum
        (S.reflexField I.datum) I.reflexPrime).carrier)
    (hf : f ≫ (B.genericShimuraVariety I.group I.level I.datum
        (S.reflexField I.datum) I.reflexPrime).structureMorphism =
      (B.genericShimuraVariety I.group I.level I.datum
        (S.reflexField I.datum) I.reflexPrime).structureMorphism) :
    canonicalModelTransportSelfMap H h f ≫
      (B.genericShimuraVariety I.group H I.datum
        (S.reflexField I.datum) I.reflexPrime).structureMorphism =
      (B.genericShimuraVariety I.group I.level I.datum
        (S.reflexField I.datum) I.reflexPrime).structureMorphism := by
  subst H
  exact hf

theorem canonicalModelTransportSelfMap_square
    (C : CanonicalModelAlgebraicUniformization B I)
    (H : FiniteAdelicLevel I.group) (h : H = I.level)
    (f : (B.genericShimuraVariety I.group I.level I.datum
      (S.reflexField I.datum) I.reflexPrime).carrier ⟶
      (B.genericShimuraVariety I.group I.level I.datum
        (S.reflexField I.datum) I.reflexPrime).carrier)
    (hf : f ≫ (B.genericShimuraVariety I.group I.level I.datum
        (S.reflexField I.datum) I.reflexPrime).structureMorphism =
      (B.genericShimuraVariety I.group I.level I.datum
        (S.reflexField I.datum) I.reflexPrime).structureMorphism)
    (q : AdelicDoubleQuotient I.group I.hodgeDomain H)
    (x : (B.genericShimuraVariety I.group I.level I.datum
      (S.reflexField I.datum) I.reflexPrime).ComplexPointsOver C.uniformization.basePoint)
    (hs : C.uniformization.equiv
        (Eq.mp (congrArg (AdelicDoubleQuotient I.group I.hodgeDomain) h) q) =
      GenericShimuraVariety.ComplexPointsOver.map f hf x) :
    (C.transportLevel H h).uniformization.equiv q =
      C.transportLevel_basePoint H h ▸
        GenericShimuraVariety.ComplexPointsOver.map
          (canonicalModelTransportSelfMap H h f)
          (canonicalModelTransportSelfMap_over H h f hf) x := by
  subst H
  exact hs

/-- The same original comparison, and the actual self-map, transported solely
by level equality. The normalized point square must be proved independently. -/
noncomputable def CanonicalModelHeckeEquivariance.ofNormalizedSelfMap
    (C : CanonicalModelAlgebraicUniformization B I)
    (g : I.group.Points RationalFiniteAdeleRing)
    (h : I.level.conjugate g = I.level)
    (f : (B.genericShimuraVariety I.group I.level I.datum
      (S.reflexField I.datum) I.reflexPrime).carrier ⟶
      (B.genericShimuraVariety I.group I.level I.datum
        (S.reflexField I.datum) I.reflexPrime).carrier)
    (hf : f ≫ (B.genericShimuraVariety I.group I.level I.datum
        (S.reflexField I.datum) I.reflexPrime).structureMorphism =
      (B.genericShimuraVariety I.group I.level I.datum
        (S.reflexField I.datum) I.reflexPrime).structureMorphism)
    (hs : ∀ q, C.uniformization.equiv
        (Eq.mp (congrArg (AdelicDoubleQuotient I.group I.hodgeDomain) h)
          (adelicDoubleQuotientRightTranslate I.group I.hodgeDomain I.level g q)) =
      GenericShimuraVariety.ComplexPointsOver.map f hf (C.uniformization.equiv q)) :
    CanonicalModelHeckeEquivariance B I C g :=
  .ofLevelEquality C g h (canonicalModelTransportSelfMap _ h f)
    (canonicalModelTransportSelfMap_over _ h f hf)
    (fun q => canonicalModelTransportSelfMap_square C _ h f hf _ _ (hs q))

#print axioms canonicalModelTransportSelfMap
#print axioms canonicalModelTransportSelfMap_over
#print axioms canonicalModelTransportSelfMap_square
#print axioms CanonicalModelHeckeEquivariance.ofNormalizedSelfMap
end VasiuICM
