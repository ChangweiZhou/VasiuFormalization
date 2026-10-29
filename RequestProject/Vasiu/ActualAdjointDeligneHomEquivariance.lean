import RequestProject.Vasiu.ActualAdjointDeligneHomOrbitEquiv
import RequestProject.Vasiu.AdjointRationalHodgeDomain

/-! Equivariance of the produced full algebraic Deligne-Hom comparison.
The target action is literal inner conjugation after rational-to-real base
change; it is not an action transported along the comparison equivalence. -/
noncomputable section
namespace VasiuICM
open AffineGroupHopf GeneralLinearCoordinate ModularCurveShimura GL2Adjoint
open StandardModularHodgePeriod

theorem realAdjointMatrixPoint_mul (g k : RealGL2) :
    realAdjointMatrixPoint (g*k) = realAdjointMatrixPoint g * realAdjointMatrixPoint k := by
  simp only [realAdjointMatrixPoint, realMatrixPoint, map_mul]

/-- Actual real conjugation on complex structures agrees with conjugation
of the entire Deligne Hopf Hom, by arbitrary-conjugator independence. -/
theorem hodgeAdjointHom_real_conjugate (g : RealGL2) (J : HodgeDomain) :
    hodgeAdjointHom ⟨g*J.val*g⁻¹, hodgeConjugacyClass_conjugation_stable J.property g⟩ =
      Hom.comp (innerHom pgl2Real (realAdjointMatrixPoint g)) (hodgeAdjointHom J) := by
  let K : HodgeDomain := ⟨g*J.val*g⁻¹,
    hodgeConjugacyClass_conjugation_stable J.property g⟩
  have hk : K.val = (g*hodgeConjugator J.val J.property) * hImaginaryMatrix *
      (g*hodgeConjugator J.val J.property)⁻¹ := by
    change g*J.val*g⁻¹ = _
    calc
      g*J.val*g⁻¹ = g*(hodgeConjugator J.val J.property * hImaginaryMatrix *
          (hodgeConjugator J.val J.property)⁻¹)*g⁻¹ :=
        congrArg (fun x : RealGL2 => g*x*g⁻¹) (hodgeConjugator_spec J.val J.property)
      _ = _ := by simp only [mul_inv_rev, mul_assoc]
  change hodgeAdjointHom K = _
  rw [hodgeAdjointHom_eq_conjugate_of_spec K _ hk,
    realAdjointMatrixPoint_mul, innerHom_mul, Hom.comp_assoc]
  rfl

/-- The actual base-change point, with no choice of rational GL₂ lift. -/
def adjointRationalToRealPoint (q : pgl2.Points ℚ) : pgl2Real.Points ℝ :=
  (pointsBaseChangeEquiv pgl2 ℝ ℝ).symm
    (Points.mapAlg pgl2 (Algebra.ofId ℚ ℝ) q)

theorem adjointRationalToRealPoint_quotient (q : gl2.Points ℚ) :
    adjointRationalToRealPoint (Hom.pointsMap adjointQuotient q) =
      realAdjointMatrixPoint (rationalToRealGL2 q) := by
  apply (pointsBaseChangeEquiv pgl2 ℝ ℝ).injective
  rw [adjointRationalToRealPoint, MulEquiv.apply_symm_apply, realAdjointMatrixPoint]
  change _ = pointsBaseChangeEquiv pgl2 ℝ ℝ
    (Hom.pointsMap (adjointQuotient.baseChange ℝ) (realMatrixPoint (rationalToRealGL2 q)))
  rw [pointsBaseChangeEquiv_naturality]
  have hm : pointsBaseChangeEquiv gl2 ℝ ℝ (realMatrixPoint (rationalToRealGL2 q)) =
      Points.mapAlg gl2 (Algebra.ofId ℚ ℝ) q := by
    apply (affineGroupPointsMulEquiv (Fin 2) ℚ).injective
    simp only [realMatrixPoint, MulEquiv.apply_symm_apply]
    rw [rationalToRealGL2_eq_map]
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    rfl
  rw [hm, Hom.pointsMap_mapAlg]

/-- Exact rational-action compatibility with the already produced descended
adjoint action, now at the level of full Deligne Hopf morphisms. -/
theorem hodgeAdjointHom_rational_equivariant (q : pgl2.Points ℚ) (J : HodgeDomain) :
    hodgeAdjointHom
      (@SMul.smul _ _ adjointRationalHodgeDomain.rationalPointAction.toSMul q J) =
      Hom.comp (innerHom pgl2Real (adjointRationalToRealPoint q)) (hodgeAdjointHom J) := by
  obtain ⟨g, rfl⟩ := adjointQuotient_fieldPoints_surjective (F := ℚ) q
  rw [adjointRationalHodgeDomain_quotient_smul, adjointRationalToRealPoint_quotient]
  exact hodgeAdjointHom_real_conjugate (rationalToRealGL2 g) J

#print axioms hodgeAdjointHom_real_conjugate
#print axioms adjointRationalToRealPoint_quotient
#print axioms hodgeAdjointHom_rational_equivariant
end VasiuICM
