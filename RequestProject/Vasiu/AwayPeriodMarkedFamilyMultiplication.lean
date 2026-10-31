import RequestProject.Vasiu.PeriodArbitraryMatrixMultiplication
import RequestProject.Vasiu.AwayPeriodOriginalFinitePoint
import RequestProject.Vasiu.OriginalMarkedClassifierIsoProjection
import RequestProject.Vasiu.OriginalMarkedFamilyMatrix

/-! Actual arbitrary adelic right re-marking on the original period curve,
including the marked identity isomorphism and its chosen classifier equality. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice StandardModularPeriodWeierstrass WeierstrassCubic
open GeneralLinearTwoAwayFromPCompactness OriginalMarkedFamily AbelianSchemeCore
local instance awayPeriodFamilyMulElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)

 theorem periodLevelMatrixSection_first_mul (J : HodgeDomain) (N : ℕ) (hN : 0<N)
    (A B : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) :
    letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
    (projectiveCommGroupScheme (model J)).matrixFirstSection (𝟙 _)
      (affinePointToSection (model J) (periodLevelMatrixPoint J N hN A (1,0)))
      (affinePointToSection (model J) (periodLevelMatrixPoint J N hN A (0,1))) B.val =
      affinePointToSection (model J) (periodLevelMatrixPoint J N hN (A*B) (1,0)) := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  dsimp only [CommGroupSchemeOver.matrixFirstSection,RelativeGroupLaw.linCombOver]
  rw [affinePointToSection_nsmul,affinePointToSection_nsmul,affinePointToSection_add,
    periodLevelMatrixPoint_mul_first]

 theorem periodLevelMatrixSection_second_mul (J : HodgeDomain) (N : ℕ) (hN : 0<N)
    (A B : Matrix.GeneralLinearGroup (Fin 2) (ZMod N)) :
    letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
    (projectiveCommGroupScheme (model J)).matrixSecondSection (𝟙 _)
      (affinePointToSection (model J) (periodLevelMatrixPoint J N hN A (1,0)))
      (affinePointToSection (model J) (periodLevelMatrixPoint J N hN A (0,1))) B.val =
      affinePointToSection (model J) (periodLevelMatrixPoint J N hN (A*B) (0,1)) := by
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  dsimp only [CommGroupSchemeOver.matrixSecondSection,RelativeGroupLaw.linCombOver]
  rw [affinePointToSection_nsmul,affinePointToSection_nsmul,affinePointToSection_add,
    periodLevelMatrixPoint_mul_second]

variable (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p) (J : HodgeDomain)
variable (k u : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp))

 theorem awayPeriodOriginalMarkedFamily_mul_marked :
    let M := awayPeriodOriginalMarkedFamily p hp h3p J k
    let L := awayPeriodOriginalMarkedFamily p hp h3p J (k*u)
    let B := awayIntegralMatrixResidue p hp 3 (by decide) h3p u
    OriginalMarkedCarrierComparison (M.matrix B).family L.family
      (M.matrix B).first (M.matrix B).second L.first L.second (Iso.refl _) := by
  dsimp only
  refine ⟨Category.id_comp _,Category.comp_id _,?_,?_⟩
  · rw [Iso.refl_hom, Category.comp_id]
    apply congrArg Subtype.val
    change (projectiveCommGroupScheme (model J)).matrixFirstSection (𝟙 _)
      (affinePointToSection (model J) (periodLevelMatrixPoint J 3 (by decide) _ (1,0)))
      (affinePointToSection (model J) (periodLevelMatrixPoint J 3 (by decide) _ (0,1))) _ =
      affinePointToSection (model J) (periodLevelMatrixPoint J 3 (by decide)
        (awayIntegralMatrixResidue p hp 3 (by decide) h3p (k*u)) (1,0))
    rw [map_mul]
    exact periodLevelMatrixSection_first_mul J 3 (by decide) _ _
  · rw [Iso.refl_hom, Category.comp_id]
    apply congrArg Subtype.val
    change (projectiveCommGroupScheme (model J)).matrixSecondSection (𝟙 _)
      (affinePointToSection (model J) (periodLevelMatrixPoint J 3 (by decide) _ (1,0)))
      (affinePointToSection (model J) (periodLevelMatrixPoint J 3 (by decide) _ (0,1))) _ =
      affinePointToSection (model J) (periodLevelMatrixPoint J 3 (by decide)
        (awayIntegralMatrixResidue p hp 3 (by decide) h3p (k*u)) (0,1))
    rw [map_mul]
    exact periodLevelMatrixSection_second_mul J 3 (by decide) _ _

 theorem awayPeriodOriginalMarkedFamily_mul_classifier :
    classifierAlgHom ℚ ((awayPeriodOriginalMarkedFamily p hp h3p J k).matrix
      (awayIntegralMatrixResidue p hp 3 (by decide) h3p u)) =
    classifierAlgHom ℚ (awayPeriodOriginalMarkedFamily p hp h3p J (k*u)) :=
  (classifierAlgHom_eq_iff ℚ _ _).2
    ⟨Iso.refl _,awayPeriodOriginalMarkedFamily_mul_marked p hp h3p J k u⟩

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.awayPeriodOriginalMarkedFamily_mul_marked
#print axioms VasiuICM.StandardModularPeriodUniformization.awayPeriodOriginalMarkedFamily_mul_classifier
