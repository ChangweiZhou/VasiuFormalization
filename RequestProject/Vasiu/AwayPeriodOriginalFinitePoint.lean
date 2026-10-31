import RequestProject.Vasiu.PeriodArbitraryNativeDrinfeldBasis
import RequestProject.Vasiu.NativeGoodReductionAbelianModel
import RequestProject.Vasiu.OriginalMarkedClassifierPrescribedPoint
import RequestProject.Vasiu.OriginalMarkedClassifierPrescribedTransition
import RequestProject.Vasiu.StandardModularGL2PrincipalLevel

/-! Genuine ORIGINAL finite-stage points for arbitrary away-integral adelic
markings. The base is the actual classifier of the period curve with its
residual ordered three-basis; every higher basis uses the same explicit
compatible adelic columns. No surrogate inverse-limit model is introduced. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice StandardModularPeriodWeierstrass WeierstrassCubic
open GeneralLinearTwoAwayFromPCompactness StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree OriginalMarkedFamily
local instance awayPeriodOriginalFamilyElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)

 def awayPeriodOriginalMarkedFamily (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p)
    (J : HodgeDomain) (k : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp)) :
    OriginalMarkedFamily ℂ where
  family := ellipticCubicAbelianScheme (model J)
  relativeDimension := projectiveScheme_structure_smoothOfRelativeDimension (model J)
  first := affinePointToSection (model J) (awayPeriodLevelPoint p hp J 3 (by decide) h3p k (1,0))
  second := affinePointToSection (model J) (awayPeriodLevelPoint p hp J 3 (by decide) h3p k (0,1))
  basis := periodLevelMatrix_isDrinfeldBasis J 3 (by decide)
    (awayIntegralMatrixResidue p hp 3 (by decide) h3p k)
  three_isUnit := isUnit_iff_ne_zero.mpr (by norm_num)

 theorem awayPeriodLevelPoint_lower_of_mul_eq
    (p : ℕ) (hp : p.Prime) (J : HodgeDomain)
    (k : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp))
    (m r N : ℕ) (hm : 0<m) (hr : 0<r) (hN : 0<N)
    (hmp : Nat.Coprime m p) (hNp : Nat.Coprime N p) (he : r*m=N) :
    r • awayPeriodLevelPoint p hp J N hN hNp k (1,0) =
      awayPeriodLevelPoint p hp J m hm hmp k (1,0) ∧
    r • awayPeriodLevelPoint p hp J N hN hNp k (0,1) =
      awayPeriodLevelPoint p hp J m hm hmp k (0,1) := by
  subst N
  exact ⟨awayPeriodLevelPoint_lower_first p hp J m r hm hr hmp hNp k,
    awayPeriodLevelPoint_lower_second p hp J m r hm hr hmp hNp k⟩

 theorem awayPeriodLevelPoint_prescribed_three
    (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p) (J : HodgeDomain)
    (k : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp))
    (N : ℕ) (hN : 0 < N) (hthree : 3 ∣ N) (hNp : Nat.Coprime N p) :
    (N/3) • awayPeriodLevelPoint p hp J N hN hNp k (1,0) =
      awayPeriodLevelPoint p hp J 3 (by decide) h3p k (1,0) ∧
    (N/3) • awayPeriodLevelPoint p hp J N hN hNp k (0,1) =
      awayPeriodLevelPoint p hp J 3 (by decide) h3p k (0,1) := by
  have he : (N/3)*3 = N := Nat.div_mul_cancel hthree
  have hr : 0 < N/3 := by omega
  exact awayPeriodLevelPoint_lower_of_mul_eq p hp J k 3 (N/3) N
    (by decide) hr hN h3p hNp he


 theorem exists_awayPeriodOriginalFinitePoint
    (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p) (J : HodgeDomain)
    (k : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp))
    {i : UnitDrinfeldLevel ℚ} (hthree : 3 ∣ i.val) (hip : Nat.Coprime i.val p)
    (D : OriginalPrescribedDrinfeldAlgebra ℚ i) :
    let M := awayPeriodOriginalMarkedFamily p hp h3p J k
    let U := affinePointToSection (model J)
      (awayPeriodLevelPoint p hp J i.val (by have := i.two_le; omega) hip k (1,0))
    let V := affinePointToSection (model J)
      (awayPeriodLevelPoint p hp J i.val (by have := i.two_le; omega) hip k (0,1))
    ∃ l : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of D.carrier),
      l ≫ D.baseMap = Spec.map (CommRingCat.ofHom (classifierAlgHom ℚ M).toRingHom) ∧
      l ≫ D.first.val = (classifierProjectedSection ℚ M U).val ∧
      l ≫ D.second.val = (classifierProjectedSection ℚ M V).val := by
  let M := awayPeriodOriginalMarkedFamily p hp h3p J k
  have hi : 0 < i.val := by have := i.two_le; omega
  let U := affinePointToSection (model J) (awayPeriodLevelPoint p hp J i.val hi hip k (1,0))
  let V := affinePointToSection (model J) (awayPeriodLevelPoint p hp J i.val hi hip k (0,1))
  have hb : M.family.toCommGroupSchemeOver.IsDrinfeldBasisOver i.val (𝟙 _) U V :=
    periodLevelMatrix_isDrinfeldBasis J i.val hi (awayIntegralMatrixResidue p hp i.val (Nat.ne_of_gt hi) hip k)
  have hlow := awayPeriodLevelPoint_prescribed_three p hp h3p J k i.val hi hthree hip
  have hU : M.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (i.val/3) U = M.first := by
    change (projectiveCommGroupScheme (model J)).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (i.val/3) U = _
    rw [affinePointToSection_nsmul]
    exact congrArg (affinePointToSection (model J)) hlow.1
  have hV : M.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (i.val/3) V = M.second := by
    change (projectiveCommGroupScheme (model J)).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (i.val/3) V = _
    rw [affinePointToSection_nsmul]
    exact congrArg (affinePointToSection (model J)) hlow.2
  exact exists_classifierPrescribedPoint ℚ M D U V hb hU hV

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.awayPeriodOriginalMarkedFamily
#print axioms VasiuICM.StandardModularPeriodUniformization.exists_awayPeriodOriginalFinitePoint
