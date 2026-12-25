import RequestProject.Vasiu.PrincipalOriginalStagePeriodResidue

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

/-!
# Injectivity of the period map at every finite level

Two complex Shimura points at level `K(N)` with the same point of the actual finite stage are equal.
The level-three classifier gives the relation modulo `K(3)`; the stage point then determines the
marking modulo `N`.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularFullLevelReduction StandardModularHodgePeriod
open StandardModularIntegralLevelThree OriginalMarkedFamily
variable (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p)

theorem mem_principalLevel_of_fullAdelicOriginalStagePoint_eq (i : AwayRationalDrinfeldIndex p)
    (J : HodgeDomain) (g : FiniteAdeleMatrixGL2) (v : generalLinearTwoMatrixPrincipalLevel 3)
    (h : fullAdelicOriginalStagePoint p hp h3p i J (g * v.val) =
      fullAdelicOriginalStagePoint p hp h3p i J g) :
    v.val ∈ generalLinearTwoMatrixPrincipalLevel i.val := by
  have hi : i.val ≠ 0 := by have := i.two_le; omega
  let q := rationalAdelicLatticeBasisChange g
  let k : generalLinearTwoMatrixIntegralSubgroup :=
    ⟨rationalAdelicLatticeIntegralFactor g,rationalAdelicLatticeIntegralFactor_integral g⟩
  let w : generalLinearTwoMatrixIntegralSubgroup := ⟨v.val,v.property.1⟩
  have hf : rationalMatrixToFiniteAdeles q*(k*w).val=g*v.val := by
    change rationalMatrixToFiniteAdeles q*(k.val*v.val)=g*v.val
    rw [← mul_assoc,rationalAdelicLatticeLeftFactor_factorization g]
  rw [fullAdelicOriginalStagePoint_of_factorization p hp h3p i J _ q (k*w) hf,
    fullAdelicOriginalStagePoint_of_factorization p hp h3p i J g q k
      (rationalAdelicLatticeLeftFactor_factorization g)] at h
  have hw3 : awayIntegralMatrixResidue p hp 3 (by decide) h3p
      (fullIntegralAwayMatrixRestriction p hp w) = 1 :=
    fullIntegralAwayMatrixRestriction_principal_residue p hp 3 (by decide) h3p v
  have hr := residue_eq_of_awayPeriodOriginalStagePoint_eq p hp h3p i _
    (fullIntegralAwayMatrixRestriction p hp (k*w)) (fullIntegralAwayMatrixRestriction p hp k)
    (by rw [map_mul, map_mul, hw3, mul_one]) h
  rw [map_mul, map_mul] at hr
  exact mem_principalLevel_of_awayResidue_eq_one p hp i.val hi i.coprime w
    (mul_eq_left.mp hr)

/-- The period map to the complex points of the finite stage is injective at every level. -/
theorem principalOriginalStagePeriodMap_injective (i : AwayRationalDrinfeldIndex p) :
    Function.Injective (principalOriginalStagePeriodMap p hp h3p i) := by
  intro x y
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      intro he
      let e := GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ
        (A:=RationalFiniteAdeleRing)
      have he' : fullAdelicOriginalStagePoint p hp h3p i x.1 (e x.2) =
          fullAdelicOriginalStagePoint p hp h3p i y.1 (e y.2) := he
      have hb := congrArg (· ≫ (awayIndependentRationalStage p i).baseMap) he'
      rw [fullAdelicOriginalStagePoint_baseMap, fullAdelicOriginalStagePoint_baseMap] at hb
      obtain ⟨q,u,hJ,hg⟩ := complexUniformizationRel_of_adelicPeriodClassifyingMap_eq x y
        (algHom_eq_of_spec_eq _ _ hb)
      apply Quotient.sound
      have hJy : y.1=rationalConjugateHodgePoint q x.1 := Subtype.ext hJ
      let v : generalLinearTwoMatrixPrincipalLevel 3 := ⟨e u.val,u.property⟩
      have hstep : fullAdelicOriginalStagePoint p hp h3p i x.1 (e x.2 * v.val) =
          fullAdelicOriginalStagePoint p hp h3p i x.1 (e x.2) := by
        rw [he', hJy, hg, map_mul, map_mul, rationalToFiniteAdeles_matrix, mul_assoc]
        have hh := fullAdelicOriginalStagePoint_rational_left p hp h3p i x.1 (e x.2 * v.val)
          (GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ q)
        rw [MulEquiv.symm_apply_apply] at hh
        exact hh.symm
      exact ⟨q, ⟨u.val, mem_principalLevel_of_fullAdelicOriginalStagePoint_eq p hp h3p i
        x.1 (e x.2) v hstep⟩, hJ, hg⟩

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.principalOriginalStagePeriodMap_injective
