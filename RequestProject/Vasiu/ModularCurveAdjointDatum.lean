import RequestProject.Vasiu.ModularCurveAdjointReductivity
import RequestProject.Vasiu.ModularCurveHodgeCocharacter
import RequestProject.Vasiu.GL2AdjointFppfSurjective

/-!
# The actual modular-curve adjoint datum
-/

namespace VasiuICM
namespace ModularCurveShimura

/-- The rational adjoint group of the modular-curve `GL₂` datum, represented
as the scheme-theoretic image of conjugation on `sl₂`. -/
noncomputable abbrev adjointGroup : AffineGroupHopf ℚ :=
  GL2Adjoint.pgl2

/-- Its real scalar extension. -/
noncomputable abbrev adjointRealGroup : AffineGroupHopf ℝ :=
  GL2Adjoint.pgl2Real

/-- The actual adjoint Deligne morphism, obtained from the modular-curve Hodge
morphism by the represented quotient `GL₂ → PGL₂`. -/
noncomputable def adjointH :
    AffineGroupHopf.Hom DeligneTorus.affineGroup adjointRealGroup :=
  GL2Adjoint.adjointHodgeMorphism DeligneTorus.affineGroup h

theorem adjointH_factorization :
    adjointH = AffineGroupHopf.Hom.comp GL2Adjoint.adjointQuotientReal h :=
  rfl

/-- The actual central quotient presentation underlying the adjoint group. -/
theorem adjointGroup_quotientPresentation :
    AffineGroupHopf.Hom.IsCentralQuotientPresentation
      GL2Adjoint.centre GL2Adjoint.adjointQuotient :=
  GL2Adjoint.adjointCentralQuotientPresentation

/-- Application of the standard `GL₂/Gₘ` quotient theorem to the constructed
morphism. -/
theorem adjointGroup_isCentralQuotient
    : AffineGroupHopf.Hom.IsCentralQuotient
      GL2Adjoint.centre GL2Adjoint.adjointQuotient :=
  GL2Adjoint.adjointCentralQuotient
    GL2Adjoint.standardAdjointQuotientFppfTheorem

/-- The (weak, root-generation) reductivity clause `IsReductive` required by
the public good-Hodge-cover source data, derived from the actual `GL₂` root datum and central quotient via the
exact SGA 3 central-quotient theorem. -/
theorem adjointGroup_isReductive
    (R : GL2Adjoint.SGA3AdjointQuotientReductivity) :
    AffineGroupHopf.IsReductive adjointGroup :=
  GL2Adjoint.pgl2_isReductive
    GL2Adjoint.standardAdjointQuotientFppfTheorem R

/-- The reflex field constructed from the absolute-Galois stabilizer of the
actual Hodge-cocharacter conjugacy class.  The identification of the
cocharacter extracted from `h` with the standard complexified matrix, and its
conjugacy to the rational representative used here, are proved in
`DeligneComplexSplitting`. -/
noncomputable abbrev adjointReflexField : ReflexNumberField :=
  ModularCurveCocharacter.reflexField

theorem adjointReflexField_eq_rat :
    adjointReflexField = ReflexNumberField.rat :=
  ModularCurveCocharacter.reflexField_eq_rat

end ModularCurveShimura
end VasiuICM
