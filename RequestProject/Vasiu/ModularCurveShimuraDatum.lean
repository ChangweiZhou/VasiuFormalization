import RequestProject.Vasiu.ActualHodgeTypeDatum
import RequestProject.Vasiu.GL2DeligneAxioms

namespace VasiuICM

namespace ActualShimura

/-- The actual rank-two Shimura-datum conditions needed by the modular curve.
The group, Hodge morphism, and represented matrix are concrete; SV1--SV3 are
the definitions in `GL2DeligneAxioms`. -/
structure ModularCurveDatum where
  h : AffineGroupHopf.Hom DeligneTorus.affineGroup
    ModularCurveShimura.realBaseChange
  reductive : AffineGroupHopf.IsReductive ModularCurveShimura.rationalGroup
  polarized : IsPolarizedWeightMinusOne 2
    (representedHodgeMatrix ModularCurveShimura.rationalGroup 2 h
      (AffineGroupHopf.Hom.id ModularCurveShimura.rationalGroup))
    (standardSymplecticOn ℚ)
  hodgeCondition : GL2DeligneAxioms.DeligneHodgeCondition
    (representedHodgeMatrix ModularCurveShimura.rationalGroup 2 h
      (AffineGroupHopf.Hom.id ModularCurveShimura.rationalGroup) :
        Matrix (Fin 2) (Fin 2) ℝ)
  cartanCondition : GL2DeligneAxioms.IsCartanInvolution
    (representedHodgeMatrix ModularCurveShimura.rationalGroup 2 h
      (AffineGroupHopf.Hom.id ModularCurveShimura.rationalGroup) :
        Matrix (Fin 2) (Fin 2) ℝ)
  noCompactFactor : GL2DeligneAxioms.HasNoCompactRationalFactor

end ActualShimura

namespace ModularCurveShimura

theorem representedHodgeMatrix_coe_eq_J :
    (ActualShimura.representedHodgeMatrix rationalGroup 2 h
      (AffineGroupHopf.Hom.id rationalGroup) :
        Matrix (Fin 2) (Fin 2) ℝ) = GL2DeligneAxioms.J := by
  rw [representedHodgeMatrix_identity,
    hImaginaryMatrix_eq_complexMultiplication]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexUnitsToGL2, complexImaginaryUnit,
      complexMultiplicationMatrix, GL2DeligneAxioms.J]

/-- The standard `g = 1` datum satisfies all three Deligne axioms by the
explicit matrix and rational-adjoint calculations. -/
noncomputable def shimuraDatum : ActualShimura.ModularCurveDatum where
  h := h
  reductive := GL2SplitReductive.isReductive
  polarized := standard_isPolarizedWeightMinusOne
  hodgeCondition := by
    rw [representedHodgeMatrix_coe_eq_J]
    exact GL2DeligneAxioms.J_deligneHodgeCondition
  cartanCondition := by
    rw [representedHodgeMatrix_coe_eq_J]
    exact GL2DeligneAxioms.J_isCartanInvolution
  noCompactFactor := GL2DeligneAxioms.hasNoCompactRationalFactor

/-- The trivial morphism from the Deligne torus to the real group. -/
noncomputable def trivialH :
    AffineGroupHopf.Hom DeligneTorus.affineGroup realBaseChange :=
  BialgHom.comp
    (Bialgebra.unitBialgHom ℝ DeligneTorus.affineGroup.Coord)
    (Bialgebra.counitBialgHom ℝ realBaseChange.Coord)

theorem trivialH_imaginaryRealPoint :
    AffineGroupHopf.Hom.pointsMap trivialH DeligneTorus.imaginaryRealPoint = 1 := by
  ext a
  change DeligneTorus.imaginaryRealPoint (trivialH a) =
    algebraMap ℝ ℝ (Coalgebra.counit a)
  change DeligneTorus.imaginaryRealPoint
      (algebraMap ℝ DeligneTorus.affineGroup.Coord (Coalgebra.counit a)) =
    Coalgebra.counit a
  exact DeligneTorus.imaginaryRealPoint.commutes _

theorem representedHodgeMatrix_trivialH :
    (ActualShimura.representedHodgeMatrix rationalGroup 2 trivialH
      (AffineGroupHopf.Hom.id rationalGroup) :
        Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  simp [ActualShimura.representedHodgeMatrix,
    trivialH_imaginaryRealPoint]

/-- Separating example: the trivial Deligne morphism cannot underlie the
modular-curve Shimura datum, since it induces the identity rather than a
Cartan involution on the adjoint group. -/
theorem no_modularCurveDatum_with_trivialH :
    ¬ ∃ D : ActualShimura.ModularCurveDatum, D.h = trivialH := by
  rintro ⟨D, hD⟩
  have hcartan := D.cartanCondition
  rw [hD, representedHodgeMatrix_trivialH] at hcartan
  exact GL2DeligneAxioms.scalarComplexStructure_not_isCartanInvolution hcartan

end ModularCurveShimura

end VasiuICM
