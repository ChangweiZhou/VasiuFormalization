import RequestProject.Vasiu.PrincipalOriginalStagePeriodResidue

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

/-!
# Lifting a finite-stage point over a marked period curve

A point of the prescribed Drinfeld stage at level `N` whose level-three base is the classifier of a
marked period curve comes from a full integral adelic marking of the same curve. Its two sections
form a Drinfeld basis, so they differ from the period basis by a matrix modulo `N`, and that matrix
lifts to `GL₂(Ẑ)`.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice StandardModularPeriodWeierstrass
open WeierstrassCubic GeneralLinearTwoAwayFromPCompactness StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree OriginalMarkedFamily AbelianSchemeCore
local instance stageLiftElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)

/-- Every Drinfeld basis of a period curve is given by a matrix in the period coordinates. -/
theorem exists_periodLevelMatrix_of_isDrinfeldBasis (J : HodgeDomain) (N : ℕ) (hN : 2 ≤ N)
    (U V : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) (projectiveCommGroupScheme (model J)).hom)
    (hb : (projectiveCommGroupScheme (model J)).IsDrinfeldBasisOver N (𝟙 _) U V) :
    ∃ C : Matrix.GeneralLinearGroup (Fin 2) (ZMod N),
      affinePointToSection (model J) (periodLevelMatrixPoint J N (by omega) C (1,0)) = U ∧
      affinePointToSection (model J) (periodLevelMatrixPoint J N (by omega) C (0,1)) = V := by
  have hN0 : 0 < N := by omega
  let _ : NeZero N := ⟨by omega⟩
  let G := projectiveCommGroupScheme (model J)
  let _ : IsProper G.hom := structureMorphism_isProper (model J)
  let _ : SmoothOfRelativeDimension 1 G.hom :=
    projectiveScheme_structure_smoothOfRelativeDimension (model J)
  have hu : IsUnit (N:ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (by omega))
  let _ : Etale (G.torsion N).hom := projectiveCommGroupScheme_torsion_etale (model J) N hu
  obtain ⟨B, h1, h2⟩ := CommGroupSchemeOver.IsDrinfeldBasisOver.exists_matrix G (𝟙 _)
    (periodLevelMatrix_isDrinfeldBasis J N hN0 1) hb hN
  refine ⟨B, ?_, ?_⟩
  · rw [← h1, periodLevelMatrixSection_first_mul J N hN0 1 B, one_mul]
  · rw [← h2, periodLevelMatrixSection_second_mul J N hN0 1 B, one_mul]

variable (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p)

theorem exists_integral_lift_of_stagePoint (i : AwayRationalDrinfeldIndex p) (J : HodgeDomain)
    (k0 : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp))
    (l : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of (awayIndependentRationalStage p i).carrier))
    (hl : l ≫ (awayIndependentRationalStage p i).baseMap = Spec.map (CommRingCat.ofHom
      (classifierAlgHom ℚ (awayPeriodOriginalMarkedFamily p hp h3p J k0)).toRingHom)) :
    ∃ k : generalLinearTwoMatrixIntegralSubgroup,
      awayPeriodOriginalStagePoint p hp h3p J (fullIntegralAwayMatrixRestriction p hp k) i = l := by
  have hi : 0 < i.val := by have := i.two_le; omega
  let D := awayIndependentRationalStage p i
  let M := awayPeriodOriginalMarkedFamily p hp h3p J k0
  let G := (universalAbelianScheme ℚ).toCommGroupSchemeOver
  let S1 := schemeHomOverComp l hl D.first
  let S2 := schemeHomOverComp l hl D.second
  have hS : G.IsDrinfeldBasisOver i.val _ S1 S2 :=
    CommGroupSchemeOver.IsDrinfeldBasisOver.test_natural G _ _ l hl i.val _ _ D.basis
  obtain ⟨U, hU⟩ := classifierProjectedSection_surjective M S1
  obtain ⟨V, hV⟩ := classifierProjectedSection_surjective M S2
  have hUV : M.family.toCommGroupSchemeOver.IsDrinfeldBasisOver i.val (𝟙 _) U V := by
    apply (classifierTransport_isDrinfeldBasis_iff ℚ M i.val U V).mp
    apply (G.isDrinfeldBasisOver_actualBaseChange_iff _ i.val _ _).mpr
    change G.IsDrinfeldBasisOver i.val _ (classifierProjectedSection ℚ M U)
      (classifierProjectedSection ℚ M V)
    rw [hU, hV]
    exact hS
  have hlow (W W3 : SchemeHomOver (𝟙 (Spec (.of ℂ))) M.family.hom)
      (E : SchemeHomOver D.baseMap G.hom) (E3 : Spec _ ⟶ (universalAbelianScheme ℚ).carrier)
      (hW : classifierProjectedSection ℚ M W = schemeHomOverComp l hl E)
      (hE : (G.toAnthropicRelativeGroupLaw.nsmul D.baseMap (i.val/3) E).val = D.baseMap ≫ E3)
      (hW3 : (classifierProjectedSection ℚ M W3).val = Spec.map (CommRingCat.ofHom
        (classifierAlgHom ℚ M).toRingHom) ≫ E3) :
      M.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) (i.val/3) W = W3 := by
    apply classifierProjectedSection_injective M
    apply Subtype.ext
    rw [classifierProjected_nsmul, hW, hW3, G.native_nsmul_val]
    rw [G.native_nsmul_val] at hE
    change (l ≫ E.val) ≫ _ = _
    rw [Category.assoc, hE, ← Category.assoc, hl]
  have hU3 := hlow U M.first D.first _ hU D.first_lower (classifierProjected_first ℚ M)
  have hV3 := hlow V M.second D.second _ hV D.second_lower (classifierProjected_second ℚ M)
  obtain ⟨C, hC1, hC2⟩ := exists_periodLevelMatrix_of_isDrinfeldBasis J i.val i.two_le U V hUV
  obtain ⟨k, hk⟩ := fullIntegralAwayMatrixResidue_surjective p hp i.val (Nat.ne_of_gt hi) i.coprime C
  refine ⟨k, ?_⟩
  let k' := fullIntegralAwayMatrixRestriction p hp k
  have hk1 : affinePointToSection (model J)
      (awayPeriodLevelPoint p hp J i.val hi i.coprime k' (1,0)) = U := by
    unfold awayPeriodLevelPoint; rw [hk]; exact hC1
  have hk2 : affinePointToSection (model J)
      (awayPeriodLevelPoint p hp J i.val hi i.coprime k' (0,1)) = V := by
    unfold awayPeriodLevelPoint; rw [hk]; exact hC2
  have hdown := awayPeriodLevelPoint_prescribed_three p hp h3p J k' i.val hi i.three_dvd i.coprime
  have h3 : awayIntegralMatrixResidue p hp 3 (by decide) h3p k' =
      awayIntegralMatrixResidue p hp 3 (by decide) h3p k0 := by
    apply periodLevelMatrixPoint_basis_ext J 3 (by decide)
    · apply affinePointToSection_injective (model J)
      refine Eq.trans ?_ hU3
      rw [← hk1]
      change _ = (projectiveCommGroupScheme (model J)).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) _ _
      rw [affinePointToSection_nsmul]
      exact congrArg _ hdown.1.symm
    · apply affinePointToSection_injective (model J)
      refine Eq.trans ?_ hV3
      rw [← hk2]
      change _ = (projectiveCommGroupScheme (model J)).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) _ _
      rw [affinePointToSection_nsmul]
      exact congrArg _ hdown.2.symm
  have hM : awayPeriodOriginalMarkedFamily p hp h3p J k' = M :=
    awayPeriodOriginalMarkedFamily_eq_of_residueThree_eq p hp h3p J k' k0 h3
  have hs := awayPeriodOriginalStagePoint_spec p hp h3p J k' i
  dsimp only at hs
  apply D.points_ext_of_coefficientMap (classifierAlgHom ℚ M).toRingHom
  · exact hs.1.trans (congrArg (fun A => Spec.map (CommRingCat.ofHom
      (classifierAlgHom ℚ A).toRingHom)) hM)
  · exact hl
  · refine hs.2.1.trans ?_
    refine (awayPeriodOriginal_projectedSection_eq _ M hM _ U (heq_of_eq hk1)).trans ?_
    exact congrArg Subtype.val hU
  · refine hs.2.2.trans ?_
    refine (awayPeriodOriginal_projectedSection_eq _ M hM _ V (heq_of_eq hk2)).trans ?_
    exact congrArg Subtype.val hV

/-- Surjectivity of the period map onto stage points lying over a marked period curve. -/
theorem exists_complexShimuraPoint_of_stagePoint (i : AwayRationalDrinfeldIndex p) (J : HodgeDomain)
    (g0 : ResidualLevelThreeBasis)
    (l : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of (awayIndependentRationalStage p i).carrier))
    (hl : l ≫ (awayIndependentRationalStage p i).baseMap = Spec.map (CommRingCat.ofHom
      (residualPeriodClassifyingMap J g0).toRingHom)) :
    ∃ x : ComplexShimuraPoints (generalLinearTwoFiniteAdelePrincipalLevel i.val),
      principalOriginalStagePeriodMap p hp h3p i x = l := by
  obtain ⟨k0, hk0⟩ := integralMatrixModThree_surjective g0
  obtain ⟨k, hk⟩ := exists_integral_lift_of_stagePoint p hp h3p i J
    (fullIntegralAwayMatrixRestriction p hp k0) l (by
      rw [classifierAlgHom_awayPeriodOriginalMarkedFamily, awayIntegralMatrixResidue_three_eq, hk0]
      exact hl)
  let e := GeneralLinearCoordinate.affineGroupPointsMulEquiv (Fin 2) ℚ (A:=RationalFiniteAdeleRing)
  refine ⟨Quotient.mk _ (J, e.symm k.val), ?_⟩
  rw [principalOriginalStagePeriodMap_mk]
  change fullAdelicOriginalStagePoint p hp h3p i J (e (e.symm k.val)) = l
  rw [e.apply_symm_apply, fullAdelicOriginalStagePoint_of_factorization p hp h3p i J k.val 1 k
    (by rw [map_one, one_mul]), ← hk]
  congr 1
  apply Subtype.ext
  simp [StandardModularHodgePeriod.rationalConjugateHodgePoint]

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.exists_complexShimuraPoint_of_stagePoint
