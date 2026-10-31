import RequestProject.Vasiu.OriginalRationalClassifierOutgoingPoint
import RequestProject.Vasiu.OriginalMarkedHigherGroupComparison
import RequestProject.Vasiu.AwayPeriodClassifierNativeHigherComparison
import RequestProject.Vasiu.AwayPeriodPositiveNativeHigherComparison
import RequestProject.Vasiu.AwayPeriodOriginalLimitPoint
import RequestProject.Vasiu.AwayIndependentRationalCyclicGenerator
import Mathlib.Algebra.Algebra.Rat

/-! Unconditional actual ORIGINAL positive finite-stage comparison at every
arbitrary integral away-adelic marking. The SAME produced SL2 lift gives the
rational factorization kD=ZDk' and the target original classifier point. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra
namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularHodgePeriod StandardModularEllipticLattice
open StandardModularPeriodWeierstrass StandardModularFullLevelReduction StandardModularRationalHodgeStabilizer
open WeierstrassCubic GeneralLinearTwoAwayFromPCompactness IntegralMatrixReduction
open StandardModularUniversalProjectiveCurve StandardModularIntegralLevelThree OriginalMarkedFamily
local instance awayOriginalPositiveStageElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)

theorem exists_awayPeriodOriginalPositiveStage
    (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p) (J : HodgeDomain)
    (d : ℕ) (hd : 0 < d) (hd2 : 2 ≤ d) (hdp : Nat.Coprime d p)
    (k : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp))
    (i : AwayRationalDrinfeldIndex p) :
    let Dd := Matrix.GeneralLinearGroup.map (algebraMap ℚ (RationalAwayFromPAdeleRing p hp))
      (positiveRationalDiagonalUnit d hd)
    ∃ E : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      let z := Matrix.SpecialLinearGroup.toGL E
      let K := rationalConjugateHodgePoint (integralMatrixPoint z⁻¹) J
      ∃ k' : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp),
        k.val*Dd=(Matrix.GeneralLinearGroup.map (Int.castRingHom (RationalAwayFromPAdeleRing p hp)) z)*Dd*k'.val ∧
        awayPeriodOriginalStagePoint p hp h3p J k (awayRationalDegreeRaise p d hd2 hdp i) ≫
          awayIndependentRationalCyclicStageMap p d hd2 hdp i =
        awayPeriodOriginalStagePoint p hp h3p (positiveDiagonalPeriodHodge K d hd) k' i := by
  rcases i with ⟨m,hm,hthree,hip⟩
  obtain ⟨N,rfl⟩ := hthree
  have hN : 0 < N := by omega
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  letI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let i : AwayRationalDrinfeldIndex p := ⟨3*N,hm,dvd_mul_right 3 N,hip⟩
  let j := awayRationalDegreeRaise p d hd2 hdp i
  let D := awayIndependentRationalStage p j
  let F := awayIndependentRationalStage p i
  letI : Algebra ℚ D.carrier := outgoingSourceGroundAlgebra ℚ D
  letI : IsNoetherianRing D.carrier := originalPrescribedDrinfeldAlgebra_isNoetherian ℚ D
  have hprod : Nat.Coprime (d*(3*N)) p := hdp.mul_left hip
  have hhigh : 0 < d*(3*N) := Nat.mul_pos hd (Nat.mul_pos (by decide) hN)
  have hlow : 0 < 3*N := Nat.mul_pos (by decide) hN
  have hu : IsUnit ((d*(3*N):ℕ):ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hhigh))
  let C := awayIntegralMatrixResidue p hp (d*(3*N)) (Nat.ne_of_gt hhigh) hprod k
  let M := awayPeriodOriginalMarkedFamily p hp h3p J k
  let U := periodMatrixHigherFirst J d N hd hN C
  let V := periodMatrixHigherSecond J d N hd hN C
  let hb := periodMatrixHigherBasis J d N hd hN C
  let FT := classifierNativeHigherFamily ℚ M d N hd2 hu U V hb
  let P := nativeCyclicHigherMarkedFirst (classifierNativeCurve ℚ M) d N hd2 hu
    (classifierNativeSection ℚ M U) (classifierNativeSection ℚ M V)
    (classifierNativeHigher_basis ℚ M d N U V hb)
  let Q := nativeCyclicHigherMarkedSecond (classifierNativeCurve ℚ M) d N hd2 hu
    (classifierNativeSection ℚ M U) (classifierNativeSection ℚ M V)
    (classifierNativeHigher_basis ℚ M d N U V hb)
  let f := awayPeriodOriginalStagePoint p hp h3p J k j
  let φ : D.carrier →ₐ[ℚ] ℂ :=
    { (Spec.preimage f).hom with commutes' := fun r => RingHom.map_rat_algebraMap _ r }
  have hφ : Spec.map (CommRingCat.ofHom φ.toRingHom)=f := Spec.map_preimage f
  have hs := awayPeriodOriginalStagePoint_spec p hp h3p J k j
  have hc : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ D.baseMap=
      Spec.map (CommRingCat.ofHom (classifierAlgHom ℚ M).toRingHom) := by rw [hφ]; exact hs.1
  have hU : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ D.first.val=(classifierProjectedSection ℚ M U).val := by
    rw [hφ]; exact hs.2.1
  have hV : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ D.second.val=(classifierProjectedSection ℚ M V).val := by
    rw [hφ]; exact hs.2.2
  have hout := originalRationalClassifierPoint_outgoing_spec D F M φ hc U V hU hV d N hd2 rfl rfl hb
  obtain ⟨T₀,h₀P,h₀Q,h₀3P,h₀3Q⟩ := exists_awayPeriodClassifierNativeHigherComparison
    p hp h3p J k d N hd hN hd2 hu hprod
  obtain ⟨E,G,k',T₁,hfactor,hquot,h₁P,h₁Q⟩ := exists_awayPeriodPositiveNativeHigherComparison
    p hp J d N hd hN hd2 hu hprod k
  let z := Matrix.SpecialLinearGroup.toGL E
  let K := rationalConjugateHodgePoint (integralMatrixPoint z⁻¹) J
  let H := positiveDiagonalPeriodHodge K d hd
  let L := awayPeriodOriginalMarkedFamily p hp h3p H k'
  let P' := affinePointToSection (model H) (awayPeriodLevelPoint p hp H (3*N) hlow hip k' (1,0))
  let Q' := affinePointToSection (model H) (awayPeriodLevelPoint p hp H (3*N) hlow hip k' (0,1))
  let T : Grp.mk FT.family.toCommGroupSchemeOver.overObj ≅ Grp.mk L.family.toCommGroupSchemeOver.overObj := T₀ ≪≫ T₁
  have hTP : P.val ≫ T.hom.hom.hom.left=P'.val := by
    change P.val ≫ (T₀.hom.hom.hom.left ≫ T₁.hom.hom.hom.left)=P'.val
    rw [← Category.assoc,h₀P]
    exact h₁P
  have hTQ : Q.val ≫ T.hom.hom.hom.left=Q'.val := by
    change Q.val ≫ (T₀.hom.hom.hom.left ≫ T₁.hom.hom.hom.left)=Q'.val
    rw [← Category.assoc,h₀Q]
    exact h₁Q
  have hP : FT.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N P=FT.first :=
    nativeCyclicHigherMarked_lower_first _ d N hd2 hu _ _ _
  have hQ : FT.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N Q=FT.second :=
    nativeCyclicHigherMarked_lower_second _ d N hd2 hu _ _ _
  have hlowpoints := awayPeriodLevelPoint_lower_of_mul_eq p hp H k' 3 N (3*N)
    (by decide) hN hlow h3p hip (Nat.mul_comm N 3)
  have hP' : L.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N P'=L.first := by
    change (projectiveCommGroupScheme (model H)).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N P'=L.first
    dsimp only [P']
    rw [affinePointToSection_nsmul]
    exact congrArg (affinePointToSection (model H)) hlowpoints.1
  have hQ' : L.family.toCommGroupSchemeOver.toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N Q'=L.second := by
    change (projectiveCommGroupScheme (model H)).toAnthropicRelativeGroupLaw.nsmul (𝟙 _) N Q'=L.second
    dsimp only [Q']
    rw [affinePointToSection_nsmul]
    exact congrArg (affinePointToSection (model H)) hlowpoints.2
  letI : IsProper (structureMorphism (model H)) := structureMorphism_isProper (model H)
  letI : IsSeparated L.family.hom := by change IsSeparated (structureMorphism (model H)); infer_instance
  let e := FT.family.toCommGroupSchemeOver.groupObjectIsoCarrier L.family.toCommGroupSchemeOver T
  have he := nativeGroupIso_higher_marked FT L T P Q P' Q' N hP hQ hP' hQ' hTP hTQ
  have hclass : classifierAlgHom ℚ FT=classifierAlgHom ℚ L :=
    (classifierAlgHom_eq_iff ℚ FT L).2 ⟨e,he⟩
  have hprojP := classifierProjectedSection_markedIso ℚ FT L e he P P' hTP
  have hprojQ := classifierProjectedSection_markedIso ℚ FT L e he Q Q' hTQ
  have ht := awayPeriodOriginalStagePoint_spec p hp h3p H k' i
  have hstage : awayIndependentRationalCyclicStageMap p d hd2 hdp i =
      originalCyclicOutgoingMap ℚ D d N hd2 rfl F rfl := by
    have hdiv : (3*N)/3=N := by omega
    letI : NeZero ((3*N)/3) := ⟨by rw [hdiv]; exact Nat.ne_of_gt hN⟩
    unfold awayIndependentRationalCyclicStageMap originalCyclicRaisedStageMap
    change originalCyclicOutgoingMap ℚ D d ((3*N)/3) hd2 _ F _ = _
    simp only [hdiv]
  refine ⟨E,k',hfactor,?_⟩
  change f ≫ awayIndependentRationalCyclicStageMap p d hd2 hdp i = awayPeriodOriginalStagePoint p hp h3p H k' i
  rw [hstage]
  dsimp only at hout
  rw [hφ] at hout
  letI : Algebra (CoordinateRing ℚ) ℂ := (classifierAlgHom ℚ L).toRingHom.toAlgebra
  apply F.points_ext
  · exact hout.1.trans (congrArg (fun a => Spec.map (CommRingCat.ofHom a.toRingHom)) hclass)
  · exact ht.1
  · exact hout.2.1.trans (hprojP.trans ht.2.1.symm)
  · exact hout.2.2.trans (hprojQ.trans ht.2.2.symm)

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.StandardModularPeriodUniformization.exists_awayPeriodOriginalPositiveStage
