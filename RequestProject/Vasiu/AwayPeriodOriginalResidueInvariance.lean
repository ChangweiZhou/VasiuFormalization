import RequestProject.Vasiu.AwayPeriodOriginalLimitPoint

/-! Exact finite original period points depend only on the actual residue at
the given index. Residual-three equality is derived from that same residue;
no classifier equality, comparison, or transported point is supplied. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice StandardModularPeriodWeierstrass WeierstrassCubic
open GeneralLinearTwoAwayFromPCompactness StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree OriginalMarkedFamily AbelianSchemeCore
local instance awayPeriodOriginalResidueInvarianceElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)
variable (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p) (J : HodgeDomain)
variable (k l : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp))

theorem awayPeriodOriginal_residueThree_eq (i : AwayRationalDrinfeldIndex p)
    (hkl : awayIntegralMatrixResidue p hp i.val (by have := i.two_le; omega) i.coprime k =
      awayIntegralMatrixResidue p hp i.val (by have := i.two_le; omega) i.coprime l) :
    awayIntegralMatrixResidue p hp 3 (by decide) h3p k =
      awayIntegralMatrixResidue p hp 3 (by decide) h3p l := by
  have hi : 0 < i.val := by have := i.two_le; omega
  calc
    _ = Matrix.GeneralLinearGroup.map (ZMod.castHom i.three_dvd (ZMod 3))
        (awayIntegralMatrixResidue p hp i.val (Nat.ne_of_gt hi) i.coprime k) :=
      (awayIntegralMatrixResidue_reduce p hp 3 i.val (by decide) (Nat.ne_of_gt hi)
        h3p i.coprime i.three_dvd k).symm
    _ = Matrix.GeneralLinearGroup.map (ZMod.castHom i.three_dvd (ZMod 3))
        (awayIntegralMatrixResidue p hp i.val (Nat.ne_of_gt hi) i.coprime l) :=
      congrArg (Matrix.GeneralLinearGroup.map (ZMod.castHom i.three_dvd (ZMod 3))) hkl
    _ = _ := awayIntegralMatrixResidue_reduce p hp 3 i.val (by decide) (Nat.ne_of_gt hi)
      h3p i.coprime i.three_dvd l

theorem awayPeriodOriginalMarkedFamily_eq_of_residueThree_eq
    (h3 : awayIntegralMatrixResidue p hp 3 (by decide) h3p k =
      awayIntegralMatrixResidue p hp 3 (by decide) h3p l) :
    awayPeriodOriginalMarkedFamily p hp h3p J k =
      awayPeriodOriginalMarkedFamily p hp h3p J l := by
  unfold awayPeriodOriginalMarkedFamily awayPeriodLevelPoint
  simp only [h3]

-- Equality elimination is isolated from the concrete, large family terms.
theorem awayPeriodOriginal_projectedSection_eq
    (M L : OriginalMarkedFamily ℂ) (hM : M = L)
    (U : SchemeHomOver (𝟙 (Spec (.of ℂ))) M.family.hom)
    (V : SchemeHomOver (𝟙 (Spec (.of ℂ))) L.family.hom)
    (hUV : HEq U V) :
    (classifierProjectedSection ℚ M U).val =
      (classifierProjectedSection ℚ L V).val := by
  subst L
  have h : U = V := eq_of_heq hUV
  subst V
  rfl

theorem awayPeriodOriginal_higherSection_eq_of_residue_eq
    (i : AwayRationalDrinfeldIndex p) (x : ZMod i.val × ZMod i.val)
    (hkl : awayIntegralMatrixResidue p hp i.val (by have := i.two_le; omega) i.coprime k =
      awayIntegralMatrixResidue p hp i.val (by have := i.two_le; omega) i.coprime l) :
    affinePointToSection (model J)
      (awayPeriodLevelPoint p hp J i.val (by have := i.two_le; omega) i.coprime k x) =
    affinePointToSection (model J)
      (awayPeriodLevelPoint p hp J i.val (by have := i.two_le; omega) i.coprime l x) := by
  unfold awayPeriodLevelPoint
  rw [hkl]

theorem awayPeriodOriginalStagePoint_eq_of_residue_eq (i : AwayRationalDrinfeldIndex p)
    (hkl : awayIntegralMatrixResidue p hp i.val (by have := i.two_le; omega) i.coprime k =
      awayIntegralMatrixResidue p hp i.val (by have := i.two_le; omega) i.coprime l) :
    awayPeriodOriginalStagePoint p hp h3p J k i =
      awayPeriodOriginalStagePoint p hp h3p J l i := by
  have hi : 0 < i.val := by have := i.two_le; omega
  let D := awayIndependentRationalStage p i
  let M := awayPeriodOriginalMarkedFamily p hp h3p J k
  let L := awayPeriodOriginalMarkedFamily p hp h3p J l
  have hM : M = L := awayPeriodOriginalMarkedFamily_eq_of_residueThree_eq p hp h3p J k l
    (awayPeriodOriginal_residueThree_eq p hp h3p k l i hkl)
  have hc : classifierAlgHom ℚ M = classifierAlgHom ℚ L :=
    congrArg (classifierAlgHom ℚ) hM
  let U := affinePointToSection (model J) (awayPeriodLevelPoint p hp J i.val hi i.coprime k (1,0))
  let V := affinePointToSection (model J) (awayPeriodLevelPoint p hp J i.val hi i.coprime k (0,1))
  let U' := affinePointToSection (model J) (awayPeriodLevelPoint p hp J i.val hi i.coprime l (1,0))
  let V' := affinePointToSection (model J) (awayPeriodLevelPoint p hp J i.val hi i.coprime l (0,1))
  have hU : U = U' := awayPeriodOriginal_higherSection_eq_of_residue_eq p hp J k l i (1,0) hkl
  have hV : V = V' := awayPeriodOriginal_higherSection_eq_of_residue_eq p hp J k l i (0,1) hkl
  have hP := awayPeriodOriginal_projectedSection_eq M L hM U U' (heq_of_eq hU)
  have hQ := awayPeriodOriginal_projectedSection_eq M L hM V V' (heq_of_eq hV)
  have hs := awayPeriodOriginalStagePoint_spec p hp h3p J k i
  have ht := awayPeriodOriginalStagePoint_spec p hp h3p J l i
  letI : Algebra (CoordinateRing ℚ) ℂ := (classifierAlgHom ℚ L).toRingHom.toAlgebra
  apply D.points_ext
  · exact hs.1.trans (congrArg (fun a => Spec.map (CommRingCat.ofHom a.toRingHom)) hc)
  · exact ht.1
  · exact hs.2.1.trans (hP.trans ht.2.1.symm)
  · exact hs.2.2.trans (hQ.trans ht.2.2.symm)

 theorem awayPeriodOriginalStagePoint_right_kernel (i : AwayRationalDrinfeldIndex p)
    (hu : awayIntegralMatrixResidue p hp i.val (by have := i.two_le; omega) i.coprime l = 1) :
    awayPeriodOriginalStagePoint p hp h3p J (k*l) i =
      awayPeriodOriginalStagePoint p hp h3p J k i := by
  apply awayPeriodOriginalStagePoint_eq_of_residue_eq p hp h3p J (k*l) k i
  rw [map_mul,hu,mul_one]

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.awayPeriodOriginalStagePoint_eq_of_residue_eq
#print axioms VasiuICM.StandardModularPeriodUniformization.awayPeriodOriginalStagePoint_right_kernel
#print axioms VasiuICM.StandardModularPeriodUniformization.awayPeriodOriginal_residueThree_eq
#print axioms VasiuICM.StandardModularPeriodUniformization.awayPeriodOriginalMarkedFamily_eq_of_residueThree_eq
#print axioms VasiuICM.StandardModularPeriodUniformization.awayPeriodOriginal_projectedSection_eq
#print axioms VasiuICM.StandardModularPeriodUniformization.awayPeriodOriginal_higherSection_eq_of_residue_eq
