import RequestProject.Conditional.CorrectedPreabelianTransferBase

open AlgebraicGeometry CategoryTheory
namespace VasiuICM

 theorem algebraicUniformization_selfMap_transport
    {E : ReflexNumberField} {w : ReflexPrimeDatum E} {Q : Type*}
    {V W : GenericShimuraVariety E w} (h : V = W)
    (U : AlgebraicComplexUniformization Q W) (t : Q → Q)
    (f : W.carrier ⟶ W.carrier)
    (hf : f ≫ W.structureMorphism = W.structureMorphism)
    (hs : ∀ q, (U.equiv (t q)).val = (U.equiv q).val ≫ f) :
    ∃ f' : V.carrier ⟶ V.carrier,
      f' ≫ V.structureMorphism = V.structureMorphism ∧
      ∀ q, ((Eq.mp (congrArg (AlgebraicComplexUniformization Q) h.symm) U).equiv (t q)).val =
        ((Eq.mp (congrArg (AlgebraicComplexUniformization Q) h.symm) U).equiv q).val ≫ f' := by
  cases h
  exact ⟨f,hf,hs⟩

end VasiuICM
