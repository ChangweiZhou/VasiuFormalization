import RequestProject.Vasiu.PeriodVariableChangePointCovariance
import RequestProject.Vasiu.ProjectiveVariableChangeEquationSections
import RequestProject.Vasiu.PeriodArbitraryLevelTorsion

/-! The SAME supplied actual period-model variable change transports every
original scheme section, not only residual three-torsion. This is the all-level
geometric bridge needed for rational/integral factorization independence. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularEllipticLattice StandardModularPeriodWeierstrass
open WeierstrassCubic StandardModularFineLevelThreeScheme PeriodLatticeVariableChangeWitness
local instance periodNativeVariableChangeElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)

 theorem periodNativeVariableChange_section (J K : HodgeDomain)
    (C : WeierstrassCurve.VariableChange ℂ) (hC : C • model J = model K) (z : ℂ) :
    (affinePointToSection (model K) (uniformizationAddHom K ((C.u:ℂ)*z))).val ≫
      (projectiveVariableChangeIsoOfCurveEq (model J) C (model K) hC).hom =
    (affinePointToSection (model J) (uniformizationAddHom J z)).val := by
  cases hp : uniformizationAddHom J z with
  | zero =>
    have hz := (uniformizationAddHom_eq_zero_iff J z).mp hp
    have hK := (uniformizationAddHom_eq_zero_iff K ((C.u:ℂ)*z)).mpr
      ((lattice_mem_variableChange C hC z).mp hz)
    rw [hK]
    change (affinePointToSection (model K) (0 : (model K).toAffine.Point)).val ≫
      (projectiveVariableChangeIsoOfCurveEq (model J) C (model K) hC).hom =
      (affinePointToSection (model J) (0 : (model J).toAffine.Point)).val
    simpa only [affinePointToSection_zero] using!
      projectiveVariableChangeIsoOfCurveEq_origin (model J) C (model K) hC
  | @some x y hP =>
    obtain ⟨hQ,hq⟩ := affine_toPoint_of_variableChange C hC
      (periodPair_discriminantNeZero J) (periodPair_discriminantNeZero K) hP hp.symm
    change WeierstrassCurve.Affine.Point.some _ _ hQ = uniformizationAddHom K ((C.u:ℂ)*z) at hq
    rw [← hq,affinePointToSection_some,affinePointToSection_some]
    apply projectiveVariableChangeIsoOfCurveEq_equationSection (model J) C (model K) hC
      (variableChangeX C x) (variableChangeY C x y) x y hQ.left hP.left
    · simp only [variableChangeX,Units.val_inv_eq_inv_val]
      field_simp [Units.ne_zero C.u]
      <;> ring
    · simp only [variableChangeX,variableChangeY,Units.val_inv_eq_inv_val]
      field_simp [Units.ne_zero C.u]
      <;> ring

 theorem periodNativeVariableChange_inverse_section (J K : HodgeDomain)
    (C : WeierstrassCurve.VariableChange ℂ) (hC : C • model J = model K) (z : ℂ) :
    (affinePointToSection (model J) (uniformizationAddHom J z)).val ≫
      (projectiveVariableChangeIsoOfCurveEq (model J) C (model K) hC).inv =
    (affinePointToSection (model K) (uniformizationAddHom K ((C.u:ℂ)*z))).val := by
  rw [← periodNativeVariableChange_section J K C hC z,Category.assoc,
    Iso.hom_inv_id,Category.comp_id]

 theorem periodNativeVariableChange_level_section (J K : HodgeDomain)
    (C : WeierstrassCurve.VariableChange ℂ) (hC : C • model J = model K)
    (N : ℕ) (a b c e : ℤ)
    (hz : (C.u:ℂ)*((a:ℂ)+(b:ℂ)*period J) = (c:ℂ)+(e:ℂ)*period K) :
    (affinePointToSection (model J) (periodLevelPoint J N a b)).val ≫
      (projectiveVariableChangeIsoOfCurveEq (model J) C (model K) hC).inv =
    (affinePointToSection (model K) (periodLevelPoint K N c e)).val := by
  unfold periodLevelPoint
  rw [periodNativeVariableChange_inverse_section]
  congr 2
  rw [← mul_div_assoc,hz]

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.periodNativeVariableChange_section
#print axioms VasiuICM.StandardModularPeriodUniformization.periodNativeVariableChange_level_section
