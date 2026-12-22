import RequestProject.Vasiu.FullAdelicOriginalPeriodPoint
import RequestProject.Vasiu.FullIntegralAwayPrincipalRestriction
import RequestProject.Vasiu.AwayPeriodOriginalResidueInvariance

-- Mathlib v4.31: instance search on adic completions of Q is slower.
set_option synthInstance.maxHeartbeats 400000

-- Mathlib v4.31: unfolding adic completions of Q is slower.
set_option maxHeartbeats 1000000

/-! Finite-level descent on the ORIGINAL principal-level complex Shimura
quotient. The output is the actual original prescribed stage, with no new
finite moduli object and no assumed right-level invariance. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularFullLevelReduction
open StandardModularHodgePeriod StandardModularEllipticLattice
variable (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p)

 def fullAdelicOriginalStagePoint (i : AwayRationalDrinfeldIndex p)
    (J : HodgeDomain) (g : FiniteAdeleMatrixGL2) :
    Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of (awayIndependentRationalStage p i).carrier) :=
  fullAdelicOriginalLimitPoint p hp h3p J g ≫ awayIndependentRationalLimitProjection p i

 theorem fullAdelicOriginalStagePoint_of_factorization (i : AwayRationalDrinfeldIndex p)
    (J : HodgeDomain) (g : FiniteAdeleMatrixGL2) (q : RationalMatrixGL2)
    (k : generalLinearTwoMatrixIntegralSubgroup)
    (h : rationalMatrixToFiniteAdeles q*k.val=g) :
    fullAdelicOriginalStagePoint p hp h3p i J g =
      awayPeriodOriginalStagePoint p hp h3p
        (rationalConjugateHodgePoint
          ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm q)⁻¹ J)
        (fullIntegralAwayMatrixRestriction p hp k) i := by
  rw [fullAdelicOriginalStagePoint,fullAdelicOriginalLimitPoint_of_factorization p hp h3p J g q k h,
    awayPeriodOriginalLimitPoint_projection]

 theorem fullAdelicOriginalStagePoint_rational_left (i : AwayRationalDrinfeldIndex p)
    (J : HodgeDomain) (g : FiniteAdeleMatrixGL2) (q : RationalMatrixGL2) :
    fullAdelicOriginalStagePoint p hp h3p i
      (rationalConjugateHodgePoint ((GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ).symm q) J)
      (rationalMatrixToFiniteAdeles q*g) = fullAdelicOriginalStagePoint p hp h3p i J g := by
  unfold fullAdelicOriginalStagePoint
  rw [fullAdelicOriginalLimitPoint_rational_left]

 theorem fullAdelicOriginalStagePoint_principal_right (i : AwayRationalDrinfeldIndex p)
    (J : HodgeDomain) (g : FiniteAdeleMatrixGL2)
    (u : generalLinearTwoMatrixPrincipalLevel i.val) :
    fullAdelicOriginalStagePoint p hp h3p i J (g*u.val) =
      fullAdelicOriginalStagePoint p hp h3p i J g := by
  let q := rationalAdelicLatticeBasisChange g
  let k : generalLinearTwoMatrixIntegralSubgroup :=
    ⟨rationalAdelicLatticeIntegralFactor g,rationalAdelicLatticeIntegralFactor_integral g⟩
  let v : generalLinearTwoMatrixIntegralSubgroup := ⟨u.val,u.property.1⟩
  have hf : rationalMatrixToFiniteAdeles q*(k*v).val=g*u.val := by
    change rationalMatrixToFiniteAdeles q*(k.val*u.val)=g*u.val
    rw [← mul_assoc,rationalAdelicLatticeLeftFactor_factorization g]
  rw [fullAdelicOriginalStagePoint_of_factorization p hp h3p i J _ q (k*v) hf,
    fullAdelicOriginalStagePoint_of_factorization p hp h3p i J g q k
      (rationalAdelicLatticeLeftFactor_factorization g),map_mul]
  exact awayPeriodOriginalStagePoint_right_kernel p hp h3p _
    (fullIntegralAwayMatrixRestriction p hp k) (fullIntegralAwayMatrixRestriction p hp v) i
    (fullIntegralAwayMatrixRestriction_principal_residue p hp i.val
      (by have := i.two_le; omega) i.coprime u)

 def principalOriginalStagePeriodMap (i : AwayRationalDrinfeldIndex p) :
    ComplexShimuraPoints (generalLinearTwoFiniteAdelePrincipalLevel i.val) →
      (Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of (awayIndependentRationalStage p i).carrier)) :=
  Quotient.lift (fun x => fullAdelicOriginalStagePoint p hp h3p i x.1
    (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ x.2)) (by
      intro x y h
      obtain ⟨q,u,hJ,hg⟩ := h
      have hJy : y.1=rationalConjugateHodgePoint q x.1 := Subtype.ext hJ
      let e := GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
        (A:=RationalFiniteAdeleRing)
      let v : generalLinearTwoMatrixPrincipalLevel i.val := ⟨e u.val,u.property⟩
      change fullAdelicOriginalStagePoint p hp h3p i x.1 (e x.2) =
        fullAdelicOriginalStagePoint p hp h3p i y.1 (e y.2)
      rw [hJy,hg,map_mul,map_mul,rationalToFiniteAdeles_matrix]
      rw [fullAdelicOriginalStagePoint_principal_right p hp h3p i _ _ v]
      have hh := fullAdelicOriginalStagePoint_rational_left p hp h3p i x.1 (e x.2)
        (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ q)
      rw [MulEquiv.symm_apply_apply] at hh
      exact hh.symm)

 theorem principalOriginalStagePeriodMap_mk (i : AwayRationalDrinfeldIndex p)
    (x : ComplexUniformizationPairs) :
    principalOriginalStagePeriodMap p hp h3p i
      (Quotient.mk (complexUniformizationSetoid (generalLinearTwoFiniteAdelePrincipalLevel i.val)) x) =
    fullAdelicOriginalStagePoint p hp h3p i x.1
      (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ x.2) := rfl

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.fullAdelicOriginalStagePoint_principal_right
#print axioms VasiuICM.StandardModularPeriodUniformization.principalOriginalStagePeriodMap
#print axioms VasiuICM.StandardModularPeriodUniformization.principalOriginalStagePeriodMap_mk
