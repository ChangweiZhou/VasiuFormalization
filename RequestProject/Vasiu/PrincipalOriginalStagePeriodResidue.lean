import RequestProject.Vasiu.PeriodFamilyClassifier
import RequestProject.Vasiu.FullIntegralMatrixResidue
import RequestProject.Vasiu.FullAdelicOriginalFinitePeriodPoint
import RequestProject.Vasiu.AwayPeriodMarkedFamilyMultiplication
import RequestProject.Vasiu.AdelicPeriodClassifierFaithfulness
import RequestProject.Vasiu.NativeGenericGroupIsoBasisTransfer
import RequestProject.Crystalline.IntrinsicDrinfeldBasisChange

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000

/-!
# Finite-stage period points determine the residue of the marking

Two Drinfeld bases over a field differ by an invertible matrix. On a fixed period curve, a point of
the prescribed Drinfeld stage at level `N` determines the marking modulo `N`, and the level-three
base of a stage point is the explicit adelic classifying map.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory NeronModelInfra GoodReductionJacobian

namespace VasiuICM.CommGroupSchemeOver
universe u
variable {R K : Type u} [CommRing R] [Field K]
  (G : CommGroupSchemeOver (Spec (CommRingCat.of R))) [IsSeparated G.hom]
  [SmoothOfRelativeDimension 1 G.hom]
  (t : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))
  {n : ℕ} [NeZero n] [Etale (G.torsion n).hom]

/-- Two Drinfeld bases over a field differ by an invertible matrix modulo `n`. -/
theorem IsDrinfeldBasisOver.exists_matrix
    {P₁ Q₁ P₂ Q₂ : SchemeHomOver t G.hom}
    (h₁ : G.IsDrinfeldBasisOver n t P₁ Q₁) (h₂ : G.IsDrinfeldBasisOver n t P₂ Q₂) (hn : 2 ≤ n) :
    ∃ A : Matrix.GeneralLinearGroup (Fin 2) (ZMod n),
      G.matrixFirstSection t P₁ Q₁ A.val = P₂ ∧ G.matrixSecondSection t P₁ Q₁ A.val = Q₂ := by
  let _ : Fact (1 < n) := ⟨hn⟩
  let L := G.drinfeldBasisChangeLinearEquiv t h₁ h₂ hn
  let L' := (LinearEquiv.finTwoArrow (ZMod n) (ZMod n)).trans
    (L.trans (LinearEquiv.finTwoArrow (ZMod n) (ZMod n)).symm)
  let A : Matrix.GeneralLinearGroup (Fin 2) (ZMod n) :=
    Matrix.GeneralLinearGroup.toLin.symm
      (LinearMap.GeneralLinearGroup.ofLinearEquiv L')
  have hA (i j : Fin 2) : A.val i j = L' (Pi.single j 1) i := by
    change LinearMap.toMatrix' (L' : (Fin 2 → ZMod n) →ₗ[ZMod n] (Fin 2 → ZMod n)) i j = _
    rw [LinearMap.toMatrix'_apply]
    congr 2
  have h00 : A.val 0 0 = (L (1,0)).1 := by rw [hA]; simp [L']
  have h10 : A.val 1 0 = (L (1,0)).2 := by rw [hA]; simp [L']
  have h01 : A.val 0 1 = (L (0,1)).1 := by rw [hA]; simp [L']
  have h11 : A.val 1 1 = (L (0,1)).2 := by rw [hA]; simp [L']
  have key (z : ZMod n × ZMod n) :
      G.toAnthropicRelativeGroupLaw.linCombOver t P₁ Q₁ (L z).1.val (L z).2.val =
        G.toAnthropicRelativeGroupLaw.linCombOver t P₂ Q₂ z.1.val z.2.val := by
    have h := congrArg (fun q : Over.mk t ⟶ G.overObj => q.left)
      (G.drinfeldBasisChange_evaluation t h₁ h₂ hn z)
    rw [G.drinfeldIndexHom_left, G.drinfeldIndexHom_left] at h
    simp only [RelativeGroupLaw.basisTupleOver, DrinfeldIndex.pairEquiv_val_div,
      DrinfeldIndex.pairEquiv_val_mod] at h
    exact Subtype.ext h
  refine ⟨A, ?_, ?_⟩
  · change G.toAnthropicRelativeGroupLaw.linCombOver t P₁ Q₁ (A.val 0 0).val (A.val 1 0).val = _
    rw [h00, h10, key]
    exact G.matrixFirstSection_one t P₂ Q₂ hn
  · change G.toAnthropicRelativeGroupLaw.linCombOver t P₁ Q₁ (A.val 0 1).val (A.val 1 1).val = _
    rw [h01, h11, key]
    exact G.matrixSecondSection_one t P₂ Q₂ hn

end VasiuICM.CommGroupSchemeOver

namespace VasiuICM.StandardModularPeriodUniformization
open ModularCurveShimura StandardModularEllipticLattice StandardModularPeriodWeierstrass
open WeierstrassCubic GeneralLinearTwoAwayFromPCompactness StandardModularUniversalProjectiveCurve
open StandardModularIntegralLevelThree OriginalMarkedFamily AbelianSchemeCore
open StandardModularFullLevelReduction StandardModularHodgePeriod
local instance stageBijectiveElliptic (J : HodgeDomain) : (model J).IsElliptic :=
  StandardModularLatticeDiscriminant.periodPair_model_isElliptic (periodPair J)

/-- A period marking determines its matrix. -/
theorem periodLevelMatrixPoint_basis_ext (J : HodgeDomain) (N : ℕ) (hN : 0 < N)
    (A B : Matrix.GeneralLinearGroup (Fin 2) (ZMod N))
    (h0 : periodLevelMatrixPoint J N hN A (1,0) = periodLevelMatrixPoint J N hN B (1,0))
    (h1 : periodLevelMatrixPoint J N hN A (0,1) = periodLevelMatrixPoint J N hN B (0,1)) :
    A = B := by
  have e0 : periodLevelBasisChange N A (1,0) = periodLevelBasisChange N B (1,0) :=
    (periodLevelTorsionEquiv J N hN).injective (Subtype.ext h0)
  have e1 : periodLevelBasisChange N A (0,1) = periodLevelBasisChange N B (0,1) :=
    (periodLevelTorsionEquiv J N hN).injective (Subtype.ext h1)
  simp only [periodLevelBasisChange_apply, mul_one, mul_zero, add_zero, zero_add,
    Prod.mk.injEq] at e0 e1
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact e0.1
  · exact e1.1
  · exact e0.2
  · exact e1.2

theorem classifierProjectedSection_injective (M : OriginalMarkedFamily ℂ) :
    Function.Injective (classifierProjectedSection ℚ M) := by
  intro U V h
  have h1 : classifierTransportSection ℚ M U = classifierTransportSection ℚ M V := by
    have := congrArg ((universalAbelianScheme ℚ).toCommGroupSchemeOver.baseChangeLiftSection _) h
    unfold classifierProjectedSection at this
    rwa [CommGroupSchemeOver.baseChangeLiftSection_project,
      CommGroupSchemeOver.baseChangeLiftSection_project] at this
  apply Subtype.ext
  exact (cancel_mono (classifierPullbackIso ℚ M).hom).1 (congrArg Subtype.val h1)

theorem classifierProjectedSection_surjective (M : OriginalMarkedFamily ℂ) :
    Function.Surjective (classifierProjectedSection ℚ M) := by
  intro S
  let S' := (universalAbelianScheme ℚ).toCommGroupSchemeOver.baseChangeLiftSection _ S
  refine ⟨⟨S'.val ≫ (classifierPullbackIso ℚ M).inv, ?_⟩, ?_⟩
  · rw [Category.assoc, Iso.inv_comp_eq _ |>.2 (classifierPullbackIso_spec ℚ M).1.symm]
    exact S'.property
  · have : classifierTransportSection ℚ M ⟨S'.val ≫ (classifierPullbackIso ℚ M).inv, by
        rw [Category.assoc, Iso.inv_comp_eq _ |>.2 (classifierPullbackIso_spec ℚ M).1.symm]
        exact S'.property⟩ = S' := by
      apply Subtype.ext
      change (S'.val ≫ (classifierPullbackIso ℚ M).inv) ≫ (classifierPullbackIso ℚ M).hom = S'.val
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    unfold classifierProjectedSection
    rw [this]
    exact CommGroupSchemeOver.baseChangeProjectSection_lift _ _ S

variable (p : ℕ) (hp : p.Prime) (h3p : Nat.Coprime 3 p)

/-- The base point of a stage point is the explicit level-three classifier. -/
theorem fullAdelicOriginalStagePoint_baseMap (i : AwayRationalDrinfeldIndex p)
    (J : HodgeDomain) (g : FiniteAdeleMatrixGL2) :
    fullAdelicOriginalStagePoint p hp h3p i J g ≫ (awayIndependentRationalStage p i).baseMap =
      Spec.map (CommRingCat.ofHom (adelicPeriodClassifyingMap J g).toRingHom) := by
  rw [fullAdelicOriginalStagePoint_of_factorization p hp h3p i J g
    (rationalAdelicLatticeBasisChange g)
    ⟨rationalAdelicLatticeIntegralFactor g, rationalAdelicLatticeIntegralFactor_integral g⟩
    (rationalAdelicLatticeLeftFactor_factorization g)]
  refine ((awayPeriodOriginalStagePoint_spec p hp h3p _ _ i).1).trans ?_
  rw [classifierAlgHom_awayPeriodOriginalMarkedFamily, awayIntegralMatrixResidue_three_eq]
  rfl

/-- On a fixed period curve, equal stage points have equal residues at the level. -/
theorem residue_eq_of_awayPeriodOriginalStagePoint_eq (i : AwayRationalDrinfeldIndex p)
    (J : HodgeDomain) (k l : generalLinearTwoAwayFromPMatrixIntegralSubgroup (q:=p) (hq:=hp))
    (h3 : awayIntegralMatrixResidue p hp 3 (by decide) h3p k =
      awayIntegralMatrixResidue p hp 3 (by decide) h3p l)
    (h : awayPeriodOriginalStagePoint p hp h3p J k i =
      awayPeriodOriginalStagePoint p hp h3p J l i) :
    awayIntegralMatrixResidue p hp i.val (by have := i.two_le; omega) i.coprime k =
      awayIntegralMatrixResidue p hp i.val (by have := i.two_le; omega) i.coprime l := by
  have hi : 0 < i.val := by have := i.two_le; omega
  have hM := awayPeriodOriginalMarkedFamily_eq_of_residueThree_eq p hp h3p J k l h3
  have hs := awayPeriodOriginalStagePoint_spec p hp h3p J k i
  have ht := awayPeriodOriginalStagePoint_spec p hp h3p J l i
  dsimp only at hs ht
  let L := awayPeriodOriginalMarkedFamily p hp h3p J l
  have aux (x : ZMod i.val × ZMod i.val)
      (hx : (classifierProjectedSection ℚ (awayPeriodOriginalMarkedFamily p hp h3p J k)
          (affinePointToSection (model J) (awayPeriodLevelPoint p hp J i.val hi i.coprime k x))).val =
        (classifierProjectedSection ℚ L
          (affinePointToSection (model J)
            (awayPeriodLevelPoint p hp J i.val hi i.coprime l x))).val) :
      awayPeriodLevelPoint p hp J i.val hi i.coprime k x =
        awayPeriodLevelPoint p hp J i.val hi i.coprime l x := by
    have h1 := awayPeriodOriginal_projectedSection_eq (awayPeriodOriginalMarkedFamily p hp h3p J k)
      L hM (affinePointToSection (model J) (awayPeriodLevelPoint p hp J i.val hi i.coprime k x))
      (affinePointToSection (model J) (awayPeriodLevelPoint p hp J i.val hi i.coprime k x)) HEq.rfl
    exact affinePointToSection_injective (model J)
      (classifierProjectedSection_injective L (Subtype.ext (h1.symm.trans hx)))
  apply periodLevelMatrixPoint_basis_ext J i.val hi
  · exact aux (1,0) (hs.2.1.symm.trans ((congrArg (· ≫ _) h).trans ht.2.1))
  · exact aux (0,1) (hs.2.2.symm.trans ((congrArg (· ≫ _) h).trans ht.2.2))

end VasiuICM.StandardModularPeriodUniformization
#print axioms VasiuICM.CommGroupSchemeOver.IsDrinfeldBasisOver.exists_matrix
#print axioms VasiuICM.StandardModularPeriodUniformization.fullAdelicOriginalStagePoint_baseMap
#print axioms VasiuICM.StandardModularPeriodUniformization.residue_eq_of_awayPeriodOriginalStagePoint_eq
