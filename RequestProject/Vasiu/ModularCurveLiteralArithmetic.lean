import RequestProject.Vasiu.ModularCurveLiteralBoundary
import RequestProject.Conditional.CorrectedPreabelianTransferDataCore
import RequestProject.Concrete.GeneralLinearBaseChange
import RequestProject.Concrete.SplitTorusBaseChange
import RequestProject.Vasiu.ModularCurveGoodLattice
import RequestProject.Vasiu.StandardModularPGL2IntegralModel
import RequestProject.Vasiu.StandardModularGoodEmbedding
import RequestProject.Vasiu.StandardModularUnramifiedHyperspecial

/-! Exact arithmetic group models and good-Hodge supplier, without old ICM
production or Target-M residual wrappers. No new premise or theorem claim. -/
namespace VasiuICM.ModularCurveLiteralSemantics
open ActualShimura ModularCurveToricTargetHodgeCompatibility
/-! ## Direct modular good-Hodge-cover supplier -/

noncomputable local instance integralGL2Hopf (p : ℕ) (hp : p.Prime) :
    HopfAlgebra (IntLocalizedAt p hp)
      (GeneralLinearCoordinate.Coordinate (Fin 2) (IntLocalizedAt p hp)) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) (IntLocalizedAt p hp)

noncomputable local instance rationalGL2Hopf :
    HopfAlgebra ℚ (GeneralLinearCoordinate.Coordinate (Fin 2) ℚ) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) ℚ

/-- The actual standard `GL₂/ℤ_(p)` integral model of the represented
rational modular group.  Its generic-fibre comparison is the inverse of the
constructed general-linear base-change equivalence. -/
noncomputable def standardCoverIntegralModel
    (p : ℕ) (hp : p.Prime) :
    IntegralModelAtP p hp ModularCurveShimura.rationalGroup where
  model := GeneralLinearCoordinate.affineGroup (Fin 2) (IntLocalizedAt p hp)
  modelFlat := StandardModularModelIdentification.generalLinearTwo_flat
    (IntLocalizedAt p hp)
  genericFibreComparison :=
    (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
      (Fin 2) (IntLocalizedAt p hp) ℚ).symm.toBialgHom
  genericFibreComparison_isIso :=
    (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
      (Fin 2) (IntLocalizedAt p hp) ℚ).symm.bijective

/-! ### The fixed integral model of the distinct toric target -/

/-- The actual product `GL₂ × Gₘ` over `ℤ_(p)` whose generic fibre is the
distinct modular target. -/
noncomputable def standardTargetIntegralGroup
    (p : ℕ) (hp : p.Prime) :
    AffineGroupHopf (IntLocalizedAt p hp) :=
  AffineGroupHopf.directProduct
    (standardCoverIntegralModel p hp).model
    (AffineGroupHopf.multiplicativeGroup (IntLocalizedAt p hp))

/-- Base change of the fixed integral product is the represented rational
target, using the general-linear and Laurent-coordinate comparisons on the two
factors. -/
noncomputable def standardTargetGenericFibreEquiv
    (p : ℕ) (hp : p.Prime) :
    ((standardTargetIntegralGroup p hp).baseChange ℚ).Coord ≃ₐc[ℚ]
      (ModularCurveToricTarget.group).Coord :=
  (tensorBaseChangeBialgEquiv (IntLocalizedAt p hp) ℚ
      (GeneralLinearCoordinate.Coordinate (Fin 2) (IntLocalizedAt p hp))
      (LaurentPolynomial (IntLocalizedAt p hp))).trans
    (tensorBialgEquivCongr
      (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
        (Fin 2) (IntLocalizedAt p hp) ℚ)
      (multiplicativeGroupBaseChangeEquiv (IntLocalizedAt p hp) ℚ))

/-- The internally constructed integral model of the distinct target. -/
noncomputable def standardTargetIntegralModel
    (p : ℕ) (hp : p.Prime) :
    IntegralModelAtP p hp ModularCurveToricTarget.group where
  model := standardTargetIntegralGroup p hp
  modelFlat := FixedStandardIntegralModelAtP.model_flat
    (FixedStandardIntegralModelAtP.generalLinearTwoTimesMultiplicative p hp)
  genericFibreComparison :=
    (standardTargetGenericFibreEquiv p hp).symm.toBialgHom
  genericFibreComparison_isIso :=
    (standardTargetGenericFibreEquiv p hp).symm.bijective

/-- The first projection of the fixed product exists integrally. -/
noncomputable def standardTargetIntegralToCover
    (p : ℕ) (hp : p.Prime) :
    AffineGroupHopf.Hom
      (standardTargetIntegralGroup p hp)
      (standardCoverIntegralModel p hp).model :=
  AffineGroupHopf.directProductFst _ _

/-- The integral first projection specializes to the constructed rational
projection `GL₂ × Gₘ → GL₂`. -/
theorem standardTargetIntegralToCover_genericFibre
    (p : ℕ) (hp : p.Prime) :
    AffineGroupHopf.Hom.comp
        (standardCoverIntegralModel p hp).genericFibreComparison
        ((standardTargetIntegralToCover p hp).baseChange ℚ) =
      AffineGroupHopf.Hom.comp ModularCurveToricTarget.toCover
        (standardTargetIntegralModel p hp).genericFibreComparison := by
  apply AffineGroupHopf.Hom.ext
  intro x
  have h :
      AlgHomClass.toAlgHom (AffineGroupHopf.Hom.comp
          (standardCoverIntegralModel p hp).genericFibreComparison
          ((standardTargetIntegralToCover p hp).baseChange ℚ)) =
        AlgHomClass.toAlgHom (AffineGroupHopf.Hom.comp
          ModularCurveToricTarget.toCover
          (standardTargetIntegralModel p hp).genericFibreComparison) := by
    apply GeneralLinearCoordinate.algHom_ext_entry (Fin 2) ℚ
    intro i j
    have hentry :
        (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
          (Fin 2) (IntLocalizedAt p hp) ℚ).symm
            (GeneralLinearCoordinate.entry (Fin 2) ℚ i j) =
          (1 : ℚ) ⊗ₜ[IntLocalizedAt p hp]
            GeneralLinearCoordinate.entry (Fin 2)
              (IntLocalizedAt p hp) i j := by
      apply (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
        (Fin 2) (IntLocalizedAt p hp) ℚ).injective
      change
        GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
            (Fin 2) (IntLocalizedAt p hp) ℚ
              ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
                (Fin 2) (IntLocalizedAt p hp) ℚ).symm
                  (GeneralLinearCoordinate.entry (Fin 2) ℚ i j)) =
          GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
            (Fin 2) (IntLocalizedAt p hp) ℚ
              ((1 : ℚ) ⊗ₜ[IntLocalizedAt p hp]
                GeneralLinearCoordinate.entry (Fin 2)
                  (IntLocalizedAt p hp) i j)
      rw [BialgEquiv.apply_symm_apply]
      simp
    change
      ((standardTargetIntegralToCover p hp).baseChange ℚ)
          ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
            (Fin 2) (IntLocalizedAt p hp) ℚ).symm
              (GeneralLinearCoordinate.entry (Fin 2) ℚ i j)) =
        (standardTargetGenericFibreEquiv p hp).symm
          ((AffineGroupHopf.directProductFst
            ModularCurveShimura.rationalGroup
            (AffineGroupHopf.multiplicativeGroup ℚ))
              (GeneralLinearCoordinate.entry (Fin 2) ℚ i j))
    rw [hentry]
    rw [AffineGroupHopf.Hom.baseChange_tmul]
    rw [AffineGroupHopf.directProductFst_apply]
    change
      (1 : ℚ) ⊗ₜ[IntLocalizedAt p hp]
          (GeneralLinearCoordinate.entry (Fin 2)
              (IntLocalizedAt p hp) i j ⊗ₜ[IntLocalizedAt p hp]
            (1 : LaurentPolynomial (IntLocalizedAt p hp))) =
        (standardTargetGenericFibreEquiv p hp).symm
          (GeneralLinearCoordinate.entry (Fin 2) ℚ i j ⊗ₜ[ℚ]
            (1 : LaurentPolynomial ℚ))
    apply (standardTargetGenericFibreEquiv p hp).injective
    change
      standardTargetGenericFibreEquiv p hp
          ((1 : ℚ) ⊗ₜ[IntLocalizedAt p hp]
            (GeneralLinearCoordinate.entry (Fin 2)
                (IntLocalizedAt p hp) i j ⊗ₜ[IntLocalizedAt p hp]
              (1 : LaurentPolynomial (IntLocalizedAt p hp)))) =
        standardTargetGenericFibreEquiv p hp
          ((standardTargetGenericFibreEquiv p hp).symm
            (GeneralLinearCoordinate.entry (Fin 2) ℚ i j ⊗ₜ[ℚ]
              (1 : LaurentPolynomial ℚ)))
    rw [BialgEquiv.apply_symm_apply]
    change
      tensorBialgEquivCongr
          (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
            (Fin 2) (IntLocalizedAt p hp) ℚ)
          (multiplicativeGroupBaseChangeEquiv (IntLocalizedAt p hp) ℚ)
        (tensorBaseChangeBialgEquiv (IntLocalizedAt p hp) ℚ
          (GeneralLinearCoordinate.Coordinate (Fin 2)
            (IntLocalizedAt p hp))
          (LaurentPolynomial (IntLocalizedAt p hp))
            ((1 : ℚ) ⊗ₜ[IntLocalizedAt p hp]
              (GeneralLinearCoordinate.entry (Fin 2)
                  (IntLocalizedAt p hp) i j ⊗ₜ[IntLocalizedAt p hp]
                (1 : LaurentPolynomial (IntLocalizedAt p hp))))) =
        GeneralLinearCoordinate.entry (Fin 2) ℚ i j ⊗ₜ[ℚ]
          (1 : LaurentPolynomial ℚ)
    rw [tensorBaseChangeBialgEquiv_tmul, tensorBialgEquivCongr_tmul,
      GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv_tmul]
    rw [← Algebra.TensorProduct.one_def]
    rw [map_one, GeneralLinearCoordinate.coordinateMap_entry, one_mul]
    have hone :
        multiplicativeGroupBaseChangeEquiv (IntLocalizedAt p hp) ℚ
          (1 : ((AffineGroupHopf.multiplicativeGroup
            (IntLocalizedAt p hp)).baseChange ℚ).Coord) =
          (1 : (AffineGroupHopf.multiplicativeGroup ℚ).Coord) :=
      map_one _
    rw [hone]
  exact AlgHom.congr_fun h x

/-- The standard modular adjoint integral model on the fixed constructed
`PGL₂/ℤ_(p)` carrier. -/
noncomputable def standardAdjointIntegralModel
    (p : ℕ) (hp : p.Prime) :
    IntegralModelAtP p hp ModularCurveShimura.adjointGroup where
  model := (FixedStandardIntegralModelAtP.representedPGL2 p hp).model
  modelFlat := FixedStandardIntegralModelAtP.model_flat
    (FixedStandardIntegralModelAtP.representedPGL2 p hp)
  genericFibreComparison :=
    (FixedStandardIntegralModelAtP.representedPGL2 p hp).genericFibreComparison
  genericFibreComparison_isIso :=
    FixedStandardIntegralModelAtP.genericFibreComparison_isIsomorphism
      (FixedStandardIntegralModelAtP.representedPGL2 p hp)

/-- The constructed integral central-quotient morphism. -/
noncomputable def standardIntegralAdjointQuotient
    (p : ℕ) (hp : p.Prime) :
    AffineGroupHopf.Hom
      (standardCoverIntegralModel p hp).model
      (standardAdjointIntegralModel p hp).model :=
  GL2AdjointIntegralModel.integralAdjointQuotient p hp

/-- The integral quotient specializes to the constructed rational adjoint
quotient under the two generic-fibre comparisons. -/
theorem standardIntegralAdjointQuotient_genericFibre
    (p : ℕ) (hp : p.Prime) :
    AffineGroupHopf.Hom.comp
        (standardAdjointIntegralModel p hp).genericFibreComparison
        ((standardIntegralAdjointQuotient p hp).baseChange ℚ) =
      AffineGroupHopf.Hom.comp GL2Adjoint.adjointQuotient
        (standardCoverIntegralModel p hp).genericFibreComparison := by
  exact GL2AdjointIntegralModel.integralAdjointQuotient_genericFibre p hp

/-- The standard integral quotient carries the rational `Z_(p)`-integral
level of `GL₂` into the corresponding `PGL₂` level.  This is derived from the
integral morphism and its generic-fibre square; these rational subgroups are
not the still-open hyperspecial subgroups in `Q_p`-points. -/
theorem standardLevelCompatibility
    (p : ℕ) (hp : p.Prime) :
    (standardCoverIntegralModel p hp).rationalIntegralLevel.map
        (AffineGroupHopf.Hom.pointsMap (A := ℚ) GL2Adjoint.adjointQuotient) ≤
      (standardAdjointIntegralModel p hp).rationalIntegralLevel :=
  IntegralModelAtP.map_rationalIntegralLevel_le
    (standardCoverIntegralModel p hp)
    (standardAdjointIntegralModel p hp)
    (standardIntegralAdjointQuotient p hp)
    GL2Adjoint.adjointQuotient
    (standardIntegralAdjointQuotient_genericFibre p hp)

/-- The composite of the integral product projection with the standard
integral `GL₂ → PGL₂` quotient. -/
noncomputable def standardTargetIntegralToAdjoint
    (p : ℕ) (hp : p.Prime) :
    AffineGroupHopf.Hom
      (standardTargetIntegralGroup p hp)
      (standardAdjointIntegralModel p hp).model :=
  AffineGroupHopf.Hom.comp
    (standardIntegralAdjointQuotient p hp)
    (standardTargetIntegralToCover p hp)

/-- The integral target-to-adjoint morphism specializes to the constructed
rational composite `GL₂ × Gₘ → GL₂ → PGL₂`. -/
theorem standardTargetIntegralToAdjoint_genericFibre
    (p : ℕ) (hp : p.Prime) :
    AffineGroupHopf.Hom.comp
        (standardAdjointIntegralModel p hp).genericFibreComparison
        ((standardTargetIntegralToAdjoint p hp).baseChange ℚ) =
      AffineGroupHopf.Hom.comp ModularCurveToricTarget.toAdjoint
        (standardTargetIntegralModel p hp).genericFibreComparison := by
  rw [standardTargetIntegralToAdjoint, AffineGroupHopf.Hom.comp_baseChange]
  rw [← AffineGroupHopf.Hom.comp_assoc]
  rw [standardIntegralAdjointQuotient_genericFibre]
  rw [AffineGroupHopf.Hom.comp_assoc]
  rw [standardTargetIntegralToCover_genericFibre]
  rw [← AffineGroupHopf.Hom.comp_assoc]
  rfl

/-- The fixed target rational integral level maps into the standard cover
rational integral level; this is derived from the actual first projection. -/
theorem standardTargetToCoverLevelCompatibility
    (p : ℕ) (hp : p.Prime) :
    (standardTargetIntegralModel p hp).rationalIntegralLevel.map
        (AffineGroupHopf.Hom.pointsMap (A := ℚ)
          ModularCurveToricTarget.toCover) ≤
      (standardCoverIntegralModel p hp).rationalIntegralLevel :=
  IntegralModelAtP.map_rationalIntegralLevel_le
    (standardTargetIntegralModel p hp)
    (standardCoverIntegralModel p hp)
    (standardTargetIntegralToCover p hp)
    ModularCurveToricTarget.toCover
    (standardTargetIntegralToCover_genericFibre p hp)

/-- The fixed target rational integral level maps into the standard adjoint
rational integral level; this is derived from the actual integral composite. -/
theorem standardTargetToAdjointLevelCompatibility
    (p : ℕ) (hp : p.Prime) :
    (standardTargetIntegralModel p hp).rationalIntegralLevel.map
        (AffineGroupHopf.Hom.pointsMap (A := ℚ)
          ModularCurveToricTarget.toAdjoint) ≤
      (standardAdjointIntegralModel p hp).rationalIntegralLevel :=
  IntegralModelAtP.map_rationalIntegralLevel_le
    (standardTargetIntegralModel p hp)
    (standardAdjointIntegralModel p hp)
    (standardTargetIntegralToAdjoint p hp)
    ModularCurveToricTarget.toAdjoint
    (standardTargetIntegralToAdjoint_genericFibre p hp)

/-- **Va3, Corollary 5.8.6 (good-embedding clause).**  For an injective Hodge
embedding on a finite-dimensional symplectic space, a good lattice implies
that the embedding is good with respect to `p` once
`p ≥ max(5, dim(W) / 2)`.

This is the narrow source theorem at the existing source-facing predicates.
It is stated uniformly in the actual context, rather than as the desired
good-embedding proposition for the modular instance. -/
def VasiuCorollary586 (E : GoodEmbeddingBoundary.{0}) : Prop :=
  ∀ {G : Type} [Group G] {p : ℕ} {hp : p.Prime}
      (ctx : GoodLatticeSourceContext p hp G),
    max 5 (Module.finrank ℚ ctx.embedding.space.W / 2) ≤ p →
    E.IsGoodLatticeWithRespectTo ctx →
    E.IsGoodEmbeddingWithRespectTo ctx.embedding

/-- The narrow output of Va3 Corollary 5.8.6 used at the exact standard modular
indices.  Its represented certificate includes the numerical prime bound,
perfect lattice, full generic similitude identification, and complete
split-`A1` reductive closure; it does not assert the unformalized universal
very-well-positioned tensor-family statement. -/
theorem standardRankTwoCorollary586
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
    StandardModularGoodEmbedding.rankTwoBoundary.IsGoodEmbeddingWithRespectTo
      (ModularCurveGoodLattice.context p hp).embedding :=
  StandardModularGoodEmbedding.embedding_isGoodWithRespectTo p hp five_le_p

/-- On the actual rank-two modular context, Va3 Corollary 5.8.6 derives the
good-embedding assertion from the remaining reductivity clause of the good
lattice.  The numerical hypothesis is exactly the already carried `p ≥ 5`. -/
theorem goodEmbeddingAtP_of_reductiveZariskiClosure
    {p : ℕ} {hp : p.Prime} (E : GoodEmbeddingBoundary.{0})
    (five_le_p : 5 ≤ p)
    (corollary586 : VasiuCorollary586 E)
    (reductiveZariskiClosureAtP : E.IsReductiveZariskiClosureWithRespectTo
      (ModularCurveGoodLattice.context p hp)) :
    E.IsGoodEmbeddingWithRespectTo
      (ModularCurveGoodLattice.context p hp).embedding := by
  apply corollary586 (ModularCurveGoodLattice.context p hp)
  · simpa [ModularCurveGoodLattice.context,
      ModularCurveGoodLattice.embedding,
      ModularCurveGoodLattice.space] using five_le_p
  · exact ⟨ModularCurveGoodLattice.lattice_inducesPerfectForm p hp,
      reductiveZariskiClosureAtP⟩

/-- Construct the good-Hodge-cover source carrier with all modular Shimura
objects fixed internally. The Weil-restriction realization is the canonical
identity restriction `Res_{ℚ/ℚ}(PGL₂) ≃ PGL₂`.

Va3 Theorem 6.5.1.1(b)'s universal comparison with every abelian-type
realization is not an input here. The project does not yet construct the
derived subgroup of an arbitrary represented group, and that universal clause
is not consumed by the modular transfer. The exact target-derived maps needed
below are constructed directly in `CorrectedPreabelianTransferData`.

The source-facing good-embedding semantics remain explicit.  The complete
split `A1` presentation of the represented closure is proved separately, but
it is not treated as reductivity until an honest bridge theorem is available.
Consequently both the exact reductivity proposition and Corollary 5.8.6 remain
visible inputs here. -/
noncomputable def correctedGoodHodgeCoverSourceData
    {p : ℕ} {hp : p.Prime}
    (five_le_p : 5 ≤ p) :
    CorrectedGoodHodgeCoverSourceData p hp boundary
      StandardModularGoodEmbedding.rankTwoBoundary where
  five_le_p := five_le_p
  adjointGroup := ModularCurveShimura.adjointGroup
  totallyRealField := TotallyRealUnramifiedField.rat hp
  simpleAdjointGroupOverF := ModularCurveShimura.adjointGroup
  isWeilRestriction :=
    IsWeilRestrictionOf.identity ModularCurveShimura.adjointGroup
  coverGroup := ModularCurveShimura.rationalGroup
  coverDatum := .cover
  adjointIsShimuraPair := adjoint_isShimuraPair
  adjointIsAdjointAbelianType := adjoint_isAdjointAbelianType
  coverIsShimuraPair := cover_isShimuraPair
  coverIsHodgeType := cover_isHodgeType
  coverToAdjoint := GL2Adjoint.adjointQuotient
  coverToAdjoint_mapsDatum := quotient_mapsDatum
  coverCentre := GL2Adjoint.centre
  coverCentre_isCentral := GL2Adjoint.centre_isCentral
  coverToAdjoint_isCentralQuotient :=
    GL2Adjoint.adjointCentralQuotient
      GL2Adjoint.standardAdjointQuotientFppfTheorem
  coverDerived := ModularCurveDerived.specialLinear
  reflexFieldCompatibility := by
    rw [reflexField_eq_rat, reflexField_eq_rat]
    exact (ReflexNumberField.composite_idem ReflexNumberField.rat).symm
  goodLatticeContext := ModularCurveGoodLattice.context p hp
  goodLatticeAtP :=
    ⟨ModularCurveGoodLattice.lattice_inducesPerfectForm p hp,
      StandardModularGoodEmbedding.exactClosure_isReductiveWithRespectTo p hp⟩
  goodEmbeddingAtP := standardRankTwoCorollary586 p hp five_le_p
  coverIntegralModel :=
    standardCoverIntegralModel p hp
  adjointIntegralModel :=
    standardAdjointIntegralModel p hp
  coverPAdicLevel := fixedCoverPAdicLevel p hp
  adjointPAdicLevel := standardModularAdjointPAdicLevel p hp
  pAdicLevelCompatibility :=
    standardModularCoverPAdicLevel_mapsTo_adjoint p hp
  coverAwayFromPLevel := standardModularCoverPrimeToPPrincipalLevel p hp
    (ModularPrincipalLevelIndex.three p hp five_le_p)
  adjointAwayFromPLevel := standardModularAdjointPrimeToPAwayFromPLevel p hp
    (ModularPrincipalLevelIndex.three p hp five_le_p)
  awayFromPLevelCompatibility :=
    standardModularCoverPrimeToPPrincipalLevel_mapsTo_adjoint p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p)
  coverFiniteAdelicLevel := standardModularCoverPrimeToPFiniteAdelicLevel p hp
    (ModularPrincipalLevelIndex.three p hp five_le_p)
  adjointFiniteAdelicLevel := standardModularAdjointPrimeToPFiniteAdelicLevel p hp
    (ModularPrincipalLevelIndex.three p hp five_le_p)
  finiteAdelicLevelCompatibility :=
    standardModularCoverPrimeToPFiniteAdelicLevel_mapsTo_adjoint p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p)


#print axioms correctedGoodHodgeCoverSourceData
#print axioms standardTargetIntegralModel
end VasiuICM.ModularCurveLiteralSemantics
