import RequestProject.Vasiu.ActualAdjointDeligneHomEquivariance

/-! The literal rational inner-conjugation action on the full adjoint
Deligne-Hom orbit. The action is defined before using the produced carrier
equivalence, not transported along that equivalence. -/
noncomputable section
namespace VasiuICM
open AffineGroupHopf ModularCurveShimura GL2Adjoint

theorem adjointRationalToRealPoint_one : adjointRationalToRealPoint 1 = 1 := by
  simp only [adjointRationalToRealPoint, map_one]

theorem adjointRationalToRealPoint_mul (q r : pgl2.Points ℚ) :
    adjointRationalToRealPoint (q*r) =
      adjointRationalToRealPoint q * adjointRationalToRealPoint r := by
  simp only [adjointRationalToRealPoint, map_mul]

private theorem innerHom_one_real :
    innerHom pgl2Real 1 = AffineGroupHopf.Hom.id pgl2Real := by
  apply Hom.ext_of_pointsMap_universal
  rw [innerHom_pointsMap, Hom.pointsMap_id]
  simp only [map_one, one_mul, inv_one, mul_one]

/-- Literal full-Hom conjugation by the actual rational point over ℝ. -/
def actualAdjointHomOrbitConjugate (q : pgl2.Points ℚ)
    (f : actualAdjointHomOrbit) : actualAdjointHomOrbit :=
  ⟨Hom.comp (innerHom pgl2Real (adjointRationalToRealPoint q)) f.val, by
    obtain ⟨g, hg⟩ := f.property
    refine ⟨adjointRationalToRealPoint q * g, ?_⟩
    dsimp only at hg ⊢
    rw [innerHom_mul, Hom.comp_assoc, hg]⟩

/-- The full actual Hom orbit as a rational Hodge domain, with its literal
algebraic rational inner-conjugation action. -/
def actualAdjointHomRationalHodgeDomain : RationalHodgeDomain pgl2 where
  carrier := actualAdjointHomOrbit
  rationalPointAction := {
    smul := actualAdjointHomOrbitConjugate
    one_smul := by
      intro f
      apply Subtype.ext
      change Hom.comp (innerHom pgl2Real (adjointRationalToRealPoint 1)) f.val = f.val
      rw [adjointRationalToRealPoint_one, innerHom_one_real, Hom.comp_id]
    mul_smul := by
      intro q r f
      apply Subtype.ext
      change Hom.comp (innerHom pgl2Real (adjointRationalToRealPoint (q*r))) f.val =
        Hom.comp (innerHom pgl2Real (adjointRationalToRealPoint q))
          (Hom.comp (innerHom pgl2Real (adjointRationalToRealPoint r)) f.val)
      rw [adjointRationalToRealPoint_mul, innerHom_mul, Hom.comp_assoc] }

/-- The already proved carrier equivalence respects these two independently
constructed actions, with no change to the finite-adelic coordinate. -/
theorem hodgeActualAdjointHomOrbitEquiv_equivariant
    (q : pgl2.Points ℚ) (J : HodgeDomain) :
    hodgeActualAdjointHomOrbitEquiv
      (@SMul.smul _ _ adjointRationalHodgeDomain.rationalPointAction.toSMul q J) =
      @SMul.smul _ _ actualAdjointHomRationalHodgeDomain.rationalPointAction.toSMul
        q (hodgeActualAdjointHomOrbitEquiv J) := by
  apply Subtype.ext
  exact hodgeAdjointHom_rational_equivariant q J

#print axioms actualAdjointHomOrbitConjugate
#print axioms actualAdjointHomRationalHodgeDomain
#print axioms hodgeActualAdjointHomOrbitEquiv_equivariant
end VasiuICM
