import RequestProject.Audit.Attributes
import RequestProject.Conditional.PreabelianCorrectedPassage
import RequestProject.MoonenGoodHodgeCoverReductionCore
import RequestProject.MoonenDerivedCentreCore

/-!
# The trivial (`PUnit`/`True`) model of the Moonen semantic signatures

**AUDIT MODULE — NOT MATHEMATICS OF THE PROJECT.**

This module makes semantic trivializability a *compiled* audit rather than a
prose worry.  It constructs the all-`PUnit`/all-`True` interpretation of
`HodgeCoverTheory` and of the residual preabelian signature, runs the public
Moonen-facing endpoint on it, and proves that the endpoint's conclusion reduces
to

```lean
5 ≤ 5 ∧ True ∧ True ∧ True ∧ True
```

The moral is stated once, here: **an endpoint quantified over these signatures
is a blueprint, not a theorem about Shimura varieties.**  Gate G1 enforces that
reading; see `SEMANTIC_GATE_SPECIFICATION.md`.

The module also records a second, sharper defect that the trivial model
exposes: the *universally quantified* leaf-interface package
`SimpleClassicalGoodCoverTheoremInterfaces` is not merely trivializable, it is
**uninhabited** in this model, because it demands perfectness of the alternating
form of *every* source package, including degenerate ones.  That package is now
quarantined and unused; the live interface is the per-leaf
`SimpleClassicalLeafTheorems` carried by each factorization leaf.
-/

namespace Moonenv.TrivialModel

open VasiuICM

/-! ## The trivial interpretation -/

/-- **The trivial Hodge-cover theory.**  Every geometric predicate that *can*
be made `True` is `True`, every geometric object type is `PUnit`, and the
adjoint and derived group operations are the identity.  Nothing in this
interpretation is Shimura-theoretic.

Two conditions are *not* `True` here, because after the cluster-1 and cluster-2
architecture inversions they are no longer caller-selected: perfect alternation
of a form, and Vasiu §5.8.3's first condition on a lattice.  The remaining
external condition of §5.8.3 — reductivity of the integral Zariski closure — is
interpreted, as a toy, by "`f` lands in the honest symplectic group", i.e. all
similitude factors are `1`. -/
noncomputable def trivialTheory : HodgeCoverTheory.{0} where
  ShimuraDatum := PUnit
  IsHodgeDatum := fun _ _ _ => True
  AdjointGroup := fun G _ => G
  adjointGroup := fun {_G} [inst : Group _G] => inst
  AdjointDatum := id
  DerivedGroup := fun G _ => G
  derivedGroup := fun {_G} [inst : Group _G] => inst
  IsIsogeny := fun _ => True
  DatumProduct := fun _ _ => PUnit.unit
  ReflexField := fun _ => ReflexNumberField.rat
  ToricReflexField := fun _ => ReflexNumberField.rat
  IntegralModel := fun _ _ => PUnit
  IsIntegralModel := fun _ _ => True
  IsUnramified := fun _ _ => True
  HyperspecialLevel := fun _ _ => PUnit
  IsLevelCompatible := fun _ _ => True
  IsReductiveZariskiClosureWithRespectTo := fun ctx =>
    ∀ x, IsSimilitudeWithFactor ctx.embedding.space.psi (ctx.embedding.f x) 1
  IsGoodEmbeddingWithRespectTo := fun _ => True
  IsCentralExtension := fun _ => True
  reductiveZariskiClosure_segre := fun _ _ _ _ h₁ h₂ _ =>
    isSimilitudeWithFactor_prod (h₁ _) (h₂ _)
  goodEmbedding_segre := fun _ _ _ _ _ _ => trivial

/-- One adjoint datum of the trivial theory, at the prime `5`. -/
def trivialDatum : AdjointAbelianShimuraDatumAtPrime trivialTheory where
  Group := PUnit
  group := inferInstance
  Datum := PUnit.unit
  p := 5
  p_prime := by norm_num
  five_le_p := le_refl 5
  isAdjointAbelianDatum := trivial
  unramifiedIntegralModel := PUnit.unit
  unramifiedAtP := trivial
  hyperspecialLevel := PUnit.unit

/-! ## The trivial symplectic space and lattice

Vasiu §5.8.3's context data cannot be made `True`: a package must exhibit an
actual rational symplectic space, an actual `ℤ_(p)`-lattice of it, and an
actual map into `GSp(W,ψ)`.  The trivial interpretation exhibits the smallest
possible one, `W = PUnit`. -/

/-- Every submodule of `PUnit` is everything (and nothing). -/
theorem punit_submodule_eq_top {R : Type*} [Semiring R] [Module R PUnit]
    (L : Submodule R PUnit) : L = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  have hx : x = 0 := Subsingleton.elim _ _
  exact hx ▸ L.zero_mem

/-- The trivial rational symplectic space `W = PUnit` with the zero form, at
the prime of `trivialDatum`.

The zero form on the zero space *is* perfect alternating — the space and its
dual are both subsingletons — so `PUnit` is the smallest object that can
inhabit the strengthened Vasiu §2.1 context.  On any nonzero space the zero
form would fail the perfectness field (`VasiuICM.not_isPerfectAlternating_zero`). -/
def trivialSpace : SymplecticSpaceContext.{0} trivialDatum.p trivialDatum.p_prime where
  W := PUnit
  psi := 0
  psi_perfectAlternating := by
    refine ⟨fun _ => rfl, ?_, ?_⟩
    · intro x y _
      exact Subsingleton.elim x y
    · intro f
      refine ⟨0, LinearMap.ext fun y => ?_⟩
      have hy : y = 0 := Subsingleton.elim _ _
      have hf : f y = 0 := by rw [hy, map_zero]
      rw [hf]
      rfl

/-- `⊤ ⊆ PUnit` is a `ℤ_(p)`-lattice of the trivial space. -/
theorem trivialSpace_isLattice :
    trivialSpace.IsLattice (⊤ : Submodule (IntLocalizedAt trivialDatum.p trivialDatum.p_prime)
      trivialSpace.W) where
  fg := ⟨∅, punit_submodule_eq_top _⟩
  spans := punit_submodule_eq_top _

/-- **Vasiu §5.8.3, condition (1), for the trivial space.**  The zero form on
the trivial lattice is perfect alternating: both the module and its dual are
subsingletons.  This condition is *not* `True` by fiat — the trivial model has
to prove it. -/
theorem trivialSpace_inducesPerfectForm :
    trivialSpace.InducesPerfectFormOn
      (⊤ : Submodule (IntLocalizedAt trivialDatum.p trivialDatum.p_prime)
        trivialSpace.W) := by
  have hW : ∀ x y : trivialSpace.W, x = y := fun x y => Subsingleton.elim (α := PUnit) x y
  refine ⟨0, ⟨fun _ => rfl, ?_, ?_⟩, fun x y => ?_⟩
  · intro x y _
    exact Subtype.ext (hW _ _)
  · intro f
    refine ⟨0, ?_⟩
    ext y
    have hy : y = 0 := Subtype.ext (hW _ _)
    simp only [alternatingPairingMap, hy, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.zero_apply]
    exact (map_zero f).symm
  · simp [trivialSpace] <;> rfl

/-- All similitude factors of the trivial embedding are `1`, vacuously. -/
theorem trivialSpace_similitude_one {G : Type} [Group G]
    (f : G →* similitudeGroup trivialSpace.psi) (x : G) :
    IsSimilitudeWithFactor trivialSpace.psi (f x) 1 := by
  intro a b
  simp [trivialSpace]

/-! ## The over-quantified leaf package is uninhabited

The following two theorems are the reason the universally quantified interface
package was retired.  They are statements about the *trivial* model, hence
cheap; but they refute a hypothesis package that every classical-adjoint
endpoint used to take, so any such endpoint was vacuously conditional. -/

/-- A source package of the trivial theory whose constructed symplectic action
is the trivial action of a nontrivial group, hence not faithful. -/
def degeneratePackage : ClassicalSourceRepresentationPackage trivialTheory trivialDatum where
  dynkinType := .B 2
  F := PUnit
  K := PUnit
  SymplecticGroup := PUnit
  symplecticGroup := inferInstance
  space := trivialSpace
  symplecticRealization := 1
  lattice := ⊤
  lattice_isLattice := trivialSpace_isLattice
  BaseDatum := PUnit.unit
  ToricDatum := PUnit.unit
  sourceIntegralModel := fun _ => PUnit.unit
  sourceHyperspecial := fun _ => PUnit.unit
  commonData := fun _ =>
    { CentralTorus := Multiplicative ℤ
      AuxiliaryDerived := PUnit
      centralTorusGroup := inferInstance
      auxiliaryDerivedGroup := inferInstance
      centralAction := 1
      derivedAction := 1
      actions_commute := by intros; simp }
  aNontrivialData := fun h => absurd h (by simp [IsANontrivialCase])

/-- **No-confusion witness.**  The zero form on `ℤ` is not perfect. -/
theorem degenerate_form_not_perfect :
    ¬ Function.Bijective (alternatingPairingMap (0 : LinearMap.BilinForm ℤ ℤ)) := by
  intro hperf
  obtain ⟨x, hx⟩ := hperf.2 (LinearMap.id : ℤ →ₗ[ℤ] ℤ)
  have h1 := LinearMap.congr_fun hx (1 : ℤ)
  simp [alternatingPairingMap] at h1

/-- The universally quantified representation interface of the retired package
is uninhabited already in the trivial model. -/
theorem overQuantified_representation_interfaces_isEmpty :
    IsEmpty (∀ (A : AdjointAbelianShimuraDatumAtPrime trivialTheory)
      (U : ClassicalSourceRepresentationPackage trivialTheory A)
      (h : IsCommonClassicalCase U.dynkinType),
      ClassicalRepresentationTheorems trivialTheory A U
        (constructCommonClassicalCandidate trivialTheory A U h)) := by
  constructor
  intro H
  have hcase : IsCommonClassicalCase degeneratePackage.dynkinType := trivial
  have hinj := (H trivialDatum degeneratePackage hcase).embedding_injective
  have h1 : ((Multiplicative.ofAdd (1 : ℤ), PUnit.unit) :
      Multiplicative ℤ × PUnit) = (1, PUnit.unit) := by
    refine hinj ?_
    apply Subtype.ext
    apply LinearEquiv.toLinearMap_injective
    apply LinearMap.ext
    intro z
    exact Subsingleton.elim (α := PUnit) _ _
  have h2 : Multiplicative.ofAdd (1 : ℤ) = 1 := congrArg Prod.fst h1
  exact absurd (Multiplicative.ofAdd.injective h2) (by decide)

/-- **The quarantined universally quantified interface package is uninhabited.**
Hence every endpoint that used to take it as a hypothesis was vacuously
conditional in the trivial model.  This is why the interfaces were moved onto
the individual leaves of `ClassicalAdjointFactorization`. -/
theorem simpleClassicalInterfaces_isEmpty :
    IsEmpty (SimpleClassicalGoodCoverTheoremInterfaces trivialTheory) := by
  constructor
  intro S
  exact overQuantified_representation_interfaces_isEmpty.false fun A U h => S.commonR A U h

/-! ## A trivial leaf, and the trivial good cover -/

/-- The unique group isomorphism between the trivial product group and `PUnit`. -/
def punitProdEquiv : (PUnit × PUnit) ≃* PUnit where
  toFun _ := PUnit.unit
  invFun _ := (PUnit.unit, PUnit.unit)
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  map_mul' _ _ := rfl

/-- The zero form on `PUnit` is (vacuously) perfect: both sides of the pairing
are subsingletons. -/
theorem punit_form_perfect :
    Function.Bijective (alternatingPairingMap (0 : LinearMap.BilinForm ℤ PUnit)) := by
  constructor
  · intro x y _; exact Subsingleton.elim x y
  · intro f
    refine ⟨PUnit.unit, ?_⟩
    ext y
    have hy : y = 0 := Subsingleton.elim _ _
    simp only [alternatingPairingMap, hy, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.zero_apply]
    exact (map_zero f).symm

/-- A source package of the trivial theory in a common classical case, with the
trivial carrier. -/
def trivialPackage : ClassicalSourceRepresentationPackage trivialTheory trivialDatum where
  dynkinType := .B 2
  F := PUnit
  K := PUnit
  SymplecticGroup := PUnit
  symplecticGroup := inferInstance
  space := trivialSpace
  symplecticRealization := 1
  lattice := ⊤
  lattice_isLattice := trivialSpace_isLattice
  BaseDatum := PUnit.unit
  ToricDatum := PUnit.unit
  sourceIntegralModel := fun _ => PUnit.unit
  sourceHyperspecial := fun _ => PUnit.unit
  commonData := fun _ =>
    { CentralTorus := PUnit
      AuxiliaryDerived := PUnit
      centralTorusGroup := inferInstance
      auxiliaryDerivedGroup := inferInstance
      centralAction := 1
      derivedAction := 1
      actions_commute := by intros; simp }
  aNontrivialData := fun h => absurd h (by simp [IsANontrivialCase])

/-- The per-leaf interfaces of Claim 5.9.5, in the trivial model. -/
noncomputable def trivialLeafTheorems :
    SimpleClassicalLeafTheorems trivialTheory trivialDatum trivialPackage where
  commonH := fun _ =>
    { hodgeDatum := trivial
      adjointGroupIso := punitProdEquiv
      adjointDatum_eq := rfl
      reflexFieldCompatibility := (VasiuICM.ReflexNumberField.composite_idem _).symm }
  commonR := fun _ =>
    { embedding_injective := fun (a b : PUnit × PUnit) _ => Subsingleton.elim a b
      lattice_good := ⟨trivialSpace_inducesPerfectForm,
        trivialSpace_similitude_one _⟩
      embedding_good := trivial
      AbelianRealization := PUnit
      realizationGroup := fun _ => PUnit
      realizationGroupInst := fun _ => inferInstance
      derivedIsogeny := fun _ => 1
      deligne_universal_isogeny := fun _ => trivial }
  commonI := fun _ =>
    { integralModel_spec := trivial
      integralModel_unramified := trivial
      hyperspecial_compatible := trivial }
  commonC := fun _ =>
    { Target := PUnit
      targetGroup := inferInstance
      map := 1
      centralExtension := trivial }
  aH := fun h => h.elim
  aR := fun h => h.elim
  aI := fun h => h.elim
  aC := fun h => h.elim

/-- A one-leaf classical adjoint factorization in the trivial model. -/
noncomputable def trivialFactorization : ClassicalAdjointFactorization trivialTheory trivialDatum :=
  .simple trivialPackage trivialLeafTheorems

/-- The exact iterated quasi-product interfaces, in the trivial model. -/
noncomputable def trivialQuasiProductInterfaces :
    IteratedHodgeQuasiProductTheoremInterfaces trivialTheory where
  quasiProduct := fun _A₁ _A₂ C₁ C₂ =>
    { ProductCoverGroup := C₁.CoverGroup × C₂.CoverGroup
      productCoverGroup := inferInstance
      ProductCoverDatum := PUnit.unit
      productGroupEquiv := MulEquiv.refl _
      hodgeQuasiProduct := trivial
      adjointGroupIso := C₁.adjointGroupIso.prodCongr C₂.adjointGroupIso
      adjointDatum_eq := rfl }
  segreCompatible := fun _ _ C₁ C₂ samePrime _ =>
    ⟨1, C₁.goodLatticeAtP.2 _,
      (trivialTheory.isGoodLatticeWithRespectTo_castPrime
        C₂.goodLatticeContext samePrime.symm C₂.goodLatticeAtP).2 _⟩
  productTheorems := fun _ _ _ _ _ _ _ _ _ =>
    { UniversalAbelianRealization := PUnit
      realizationGroup := fun _ => PUnit
      realizationGroupInst := fun _ => inferInstance
      productDerivedIsogeny := fun _ => 1
      deligneUniversalIsogeny := fun _ => trivial
      reflexFieldCompatibility := (VasiuICM.ReflexNumberField.composite_idem _).symm
      integralProductModel := PUnit.unit
      integralProductModel_spec := trivial
      unramifiedProductAtP := trivial
      productHyperspecialLevel := PUnit.unit
      hyperspecialCompatibility := trivial
      CentralExtensionTarget := PUnit
      centralExtensionTargetGroup := inferInstance
      centralExtensionMap := 1
      centralExtension_spec := trivial }

/-- The trivial good Hodge cover produced by the public Claim 5.9.5 endpoint. -/
noncomputable def trivialCover : GoodHodgeCoverData trivialTheory trivialDatum :=
  goodHodgeCover_classicalAdjoint trivialTheory trivialFactorization
    trivialQuasiProductInterfaces

/-! ## The trivial residual preabelian package -/

/-- The trivial interpretation of the residual preabelian signature. -/
def trivialPreabelian : CorrectedPreabelianSourceData trivialTheory where
  adjointDatum := trivialDatum
  SourceDatum := PUnit
  sourceDatum := PUnit.unit
  IntermediateDatum := PUnit
  intermediateDatum := PUnit.unit
  TargetPreabelianDatum := PUnit
  targetPreabelianDatum := PUnit.unit
  SourceNormalization := PUnit
  sourceNormalization := PUnit.unit
  TargetNormalization := PUnit
  targetNormalization := PUnit.unit
  LevelIndex := ℕ
  levelPreorder := inferInstance
  levelNonempty := inferInstance
  FiniteLevel := fun _ => PUnit
  transition := fun _ _ => PUnit.unit
  IsFiniteEtaleTransition := fun _ _ => True
  IsCompatibleFamily := fun _ => True
  IsInverseLimit := fun _ _ => True
  IsProEtaleSourceNormalization := fun _ => True
  IsProEtaleTargetNormalization := fun _ => True
  IsOpenClosedTargetMap := fun _ _ => True
  LowerIntegralModel := PUnit
  lowerIntegralModel := PUnit.unit
  IsRegularFormallySmooth := fun _ => True
  HasSourceExtensionProperty := fun _ => True
  IsSourceSmooth := fun _ => True
  HasTargetExtensionProperty := fun _ => True
  IsTargetSmooth := fun _ => True
  IsSourceIntegralCanonicalModel := fun _ _ => True
  IsTargetIntegralCanonicalModel := fun _ _ => True
  SourceReflexFieldIdentification := True
  sourceReflexFieldIdentification := trivial
  SourceHyperspecialIdentification := True
  sourceHyperspecialIdentification := trivial
  TargetReflexFieldIdentification := True
  targetReflexFieldIdentification := trivial
  TargetHyperspecialIdentification := True
  targetHyperspecialIdentification := trivial

/-- The GST density/purity supplier, trivially. -/
def trivialFiniteLevelSupplier : GSTActualFiniteLevelSupplierTheorem trivialPreabelian where
  CanonicalWittLiftDensity := True
  ZariskiNagataPurity := True
  density := trivial
  purity := trivial
  apply_sourceDerived_chain := by intros; trivial

/-- The inverse-limit interface, trivially. -/
def trivialProEtale : FiniteEtaleSystemToProEtaleTheorem trivialPreabelian where
  finiteLevelsCompatible := trivial
  normalizationIsInverseLimit := trivial
  apply_theorem := fun _ _ _ => trivial

/-- The source descent interfaces, trivially. -/
def trivialSourceDescent : ActualSourceNormalizationDescentTheorems trivialPreabelian where
  extensionPropertyAscends := fun _ => trivial
  smoothnessAscends := fun _ _ => trivial
  uniquenessAndGenericIdentification := fun _ _ _ _ => trivial

/-- The residual `D_n^H` source conditions, trivially, for *any* cover of the
trivial theory. -/
def trivialResidualSource (C : GoodHodgeCoverData trivialTheory trivialDatum) :
    GSTResidualDnHActualSourceData trivialPreabelian C where
  n := 4
  n_ge_four := le_refl 4
  SourceCenterCondition := True
  sourceCenterCondition := trivial
  ReflexFieldCondition := True
  reflexFieldCondition := trivial
  IntermediateHasSameDerivedGroup := fun _ _ => True
  intermediateHasSameDerivedGroup := trivial
  CompatibleHyperspecial := True
  compatibleHyperspecial := trivial

/-- The target pro-étale/open-closed interface, trivially. -/
def trivialTargetNormalization (C : GoodHodgeCoverData trivialTheory trivialDatum) :
    TargetNormalizationProEtaleOpenClosedTheorem trivialPreabelian C
      (trivialResidualSource C) where
  apply_theorem := fun _ _ _ _ _ _ _ _ => ⟨trivial, trivial⟩

/-- The target smoothness interface, trivially. -/
def trivialTargetSmooth : TargetSmoothOfProEtaleAndSourceSmooth trivialPreabelian where
  apply_theorem := fun _ _ _ => trivial

/-- The target extension-property interface, trivially. -/
def trivialTargetExtension (C : GoodHodgeCoverData trivialTheory trivialDatum) :
    TargetExtensionPropertyOfFiniteDerivedIsogeny trivialPreabelian C where
  apply_theorem := fun _ _ => trivial

/-- The target ICM recognition interface, trivially. -/
def trivialTargetICM :
    TargetICMOfExtensionSmoothReflexHyperspecial trivialPreabelian where
  apply_theorem := fun _ _ _ _ => trivial

/-! ## Running the public endpoint on the trivial model -/

/-- **The public residual preabelian endpoint, applied to the trivial model.**
This is not a mathematical result; it is the certificate that the endpoint's
hypotheses are inhabited by an interpretation in which every geometric word
means `True`. -/
theorem trivialModel_preabelian_endpoint :
    CorrectedPreabelianIntegralCanonicalModelConclusion trivialPreabelian :=
  preabelian_integralCanonicalModel_corrected_p_ge_5 trivialTheory trivialPreabelian
    trivialFactorization trivialQuasiProductInterfaces
    trivialFiniteLevelSupplier trivialProEtale trivialSourceDescent trivial
    (trivialResidualSource _) (trivialTargetNormalization _) trivialTargetSmooth
    (trivialTargetExtension _) trivialTargetICM

/-- **Reduction theorem (Gate G1).**  In the trivial model the conclusion of the
public residual preabelian endpoint is definitionally

```lean
5 ≤ 5 ∧ True ∧ True ∧ True ∧ True
```

so the endpoint carries no information about integral canonical models beyond
the arithmetic inequality `5 ≤ 5`. -/
theorem trivialModel_conclusion_reduces :
    CorrectedPreabelianIntegralCanonicalModelConclusion trivialPreabelian ↔
      (5 ≤ 5 ∧ True ∧ True ∧ True ∧ True) := Iff.rfl

/-- The same statement, in the form used by the audit report: the conclusion is
propositionally `True`. -/
theorem trivialModel_conclusion_is_true :
    CorrectedPreabelianIntegralCanonicalModelConclusion trivialPreabelian ↔ True := by
  simp [trivialModel_conclusion_reduces]

/-- The Claim 5.9.5 endpoint likewise produces only trivial data here: every
*caller-selected* semantic field of the resulting cover is `True`.

Perfect alternation is deliberately absent from this list.  After the cluster-1
architecture inversion it is no longer a field of `HodgeCoverTheory`, so the
trivial interpretation cannot make it `True`; the cover really does have to
carry a form that is perfect alternating in the global sense (here the zero
form on `PUnit`, which is perfect because both sides of the pairing are
subsingletons). -/
theorem trivialModel_cover_semantics_trivial :
    trivialTheory.IsGoodEmbeddingWithRespectTo trivialCover.goodLatticeContext.embedding ∧
      trivialTheory.IsCentralExtension trivialCover.centralExtensionMap :=
  ⟨trivial, trivial⟩

/-- The semantic condition on the trivial cover that is **not** `True` by fiat:
Vasiu §5.8.3's first condition, that `ψ` induces a perfect form on the lattice,
in the global sense of `VasiuICM.IsPerfectAlternating`. -/
theorem trivialModel_cover_inducesPerfectForm :
    trivialCover.goodLatticeContext.InducesPerfectFormOnLattice :=
  trivialCover.inducesPerfectFormOnLattice

/-- The public §6.5.1 product-reduction endpoint, applied to the trivial model. -/
noncomputable def trivialProductCover :
    GoodHodgeCoverData trivialTheory
      (adjointAbelianShimuraDatumAtPrime_product trivialTheory trivialDatum trivialDatum rfl
        trivial PUnit.unit trivial PUnit.unit) :=
  goodHodgeCover_simpleFactors_to_product trivialTheory trivialDatum trivialDatum rfl
    trivialCover trivialCover
    (trivialQuasiProductInterfaces.quasiProduct trivialDatum trivialDatum
      trivialCover trivialCover)
    trivial PUnit.unit trivial PUnit.unit
    (trivialQuasiProductInterfaces.productTheorems trivialDatum trivialDatum
      trivialCover trivialCover rfl trivial PUnit.unit trivial PUnit.unit)
    (trivialQuasiProductInterfaces.segreCompatible trivialDatum trivialDatum
      trivialCover trivialCover rfl)

/-! ### Proposition-typed certificates (Gate G2 linkage)

Gate G2 requires every registered trivial-model certificate to be a
proposition whose *elaborated value* contains the endpoint constant it is
registered for, so that a certificate genuinely exercises the endpoint it
advertises.  The two cover endpoints produce data rather than a proof, so the
registered certificates are the corresponding inhabitation statements, proved
by applying the endpoint itself. -/

/-- **Trivial-model certificate for the Claim 5.9.5 endpoint.**  The endpoint
`VasiuICM.goodHodgeCover_classicalAdjoint` is applied to the trivial
interpretation; the resulting cover inhabits the good-cover type. -/
theorem trivialModel_classicalAdjoint_endpoint :
    Nonempty (GoodHodgeCoverData trivialTheory trivialDatum) :=
  ⟨goodHodgeCover_classicalAdjoint trivialTheory trivialFactorization
    trivialQuasiProductInterfaces⟩

/-- **Trivial-model certificate for the §6.5.1 product-reduction endpoint.**
The endpoint `VasiuICM.goodHodgeCover_simpleFactors_to_product` is applied to
the trivial interpretation. -/
theorem trivialModel_productCover_endpoint :
    Nonempty (GoodHodgeCoverData trivialTheory
      (adjointAbelianShimuraDatumAtPrime_product trivialTheory trivialDatum trivialDatum rfl
        trivial PUnit.unit trivial PUnit.unit)) :=
  ⟨goodHodgeCover_simpleFactors_to_product trivialTheory trivialDatum trivialDatum rfl
    trivialCover trivialCover
    (trivialQuasiProductInterfaces.quasiProduct trivialDatum trivialDatum
      trivialCover trivialCover)
    trivial PUnit.unit trivial PUnit.unit
    (trivialQuasiProductInterfaces.productTheorems trivialDatum trivialDatum
      trivialCover trivialCover rfl trivial PUnit.unit trivial PUnit.unit)
    (trivialQuasiProductInterfaces.segreCompatible trivialDatum trivialDatum
      trivialCover trivialCover rfl)⟩

/-- **Trivial-model certificate for the factored residual target endpoint.**
`VasiuICM.preabelian_integralCanonicalModel_from_goodCover_p_ge_5` is applied
directly to the trivial interpretation and the trivial cover. -/
theorem trivialModel_fromGoodCover_endpoint :
    CorrectedPreabelianIntegralCanonicalModelConclusion trivialPreabelian :=
  preabelian_integralCanonicalModel_from_goodCover_p_ge_5 trivialPreabelian trivialCover
    trivialFiniteLevelSupplier trivialProEtale trivialSourceDescent trivial
    (trivialResidualSource _) (trivialTargetNormalization _) trivialTargetSmooth
    (trivialTargetExtension _) trivialTargetICM

/-- **The simple-factor corollary of the residual preabelian endpoint, applied
to the trivial model.**  The cover is produced by
`goodHodgeCover_simpleClassical` from the single trivial leaf. -/
theorem trivialModel_simpleClassical_endpoint :
    CorrectedPreabelianIntegralCanonicalModelConclusion trivialPreabelian :=
  preabelian_integralCanonicalModel_corrected_simpleClassical_p_ge_5 trivialTheory
    trivialPreabelian trivialPackage
    trivialLeafTheorems.commonH trivialLeafTheorems.commonR
    trivialLeafTheorems.commonI trivialLeafTheorems.commonC
    trivialLeafTheorems.aH trivialLeafTheorems.aR
    trivialLeafTheorems.aI trivialLeafTheorems.aC
    trivialFiniteLevelSupplier trivialProEtale trivialSourceDescent trivial
    (trivialResidualSource _) (trivialTargetNormalization _) trivialTargetSmooth
    (trivialTargetExtension _) trivialTargetICM

/-! ## The derived-centre signature (Moonen Problem 5.9.4)

**Updated 2026-08-15 by the derived-centre architecture inversion.**  The old
all-`PUnit`/all-`True` interpretation of `VasiuICM.DerivedCentreGeometry` no
longer exists, and cannot be written: the repaired carrier has no
`GroupScheme` field, no `Morphism` field and no `quotient` operation, and its
data structure demands actual `VasiuICM.AffineGroupHopf` objects, actual
`AffineGroupHopf.ClosedSubgroup`s, an actual constructed product and actual
morphisms.  Checked fixtures recording the disappearance of those fields live
in `RequestProject/Conditional/DerivedCentreReductivity.lean`.

What survives, and is what a semantic model can still be, is the *represented*
model: actual Hopf carriers over the actual base `ℤ_(2)`, with the residual
external vocabulary (reductivity, fppf surjectivity, the fibrewise criterion)
interpreted.  In that model the conclusion of the Problem 5.9.4 endpoint still
reduces to the interpretation of `IsReductive`, which is why the endpoint stays
classified `blueprint`; the difference is that the geometric carriers can no
longer be faked. -/

/-- **The semantic model of the Problem 5.9.4 endpoint** — now the represented
model of `RequestProject/Conditional/DerivedCentreReductivity.lean`, built from
actual Hopf-algebra carriers rather than from `PUnit`. -/
theorem trivialModel_derivedCentre_endpoint :
    AffineGroupHopf.IsReductive
      DerivedCentreGeometry.RepresentedModel.data.totalClosure.toAffineGroup :=
  DerivedCentreGeometry.vasiu_lemma_3_1_6
    DerivedCentreGeometry.RepresentedModel.geometry
    DerivedCentreGeometry.RepresentedModel.diagonalizableKernelTheorem
    DerivedCentreGeometry.RepresentedModel.data
    DerivedCentreGeometry.RepresentedModel.theorems

/-- **The certificate's content, after the `IsReductive` inversion.**

Reductivity is no longer an interpreted word: the conclusion of the endpoint is
now the actual predicate `AffineGroupHopf.IsReductive`, which unfolds to the
existence of an actual split reductive datum (SGA 3 Exp. XXII–XXVI) and is
`False` for `𝔾ₐ`.  In this model it holds *for a reason*: the model's groups are
forms of the trivial group over `ℤ_(2)`, so they carry the rank-zero datum with
an empty root set.  The certificate therefore no longer shows the endpoint's
conclusion to be vacuous; what it still shows is that the endpoint's hypotheses
are inhabitable by actual represented objects, which is why the endpoint stays
classified `blueprint`: its remaining external inputs are the two source
theorems of `StandardTheorems` that this model discharges only because its
groups are trivial forms. -/
theorem trivialModel_derivedCentre_reduces :
    AffineGroupHopf.IsSplitReductive
      DerivedCentreGeometry.RepresentedModel.data.totalClosure.toAffineGroup :=
  trivialModel_derivedCentre_endpoint

/-! ## Canonical names for the trivial-model certificate

The four declarations below are the certificate's public handles.  They are
definitional aliases of the constructions above, introduced so that the
certificate can be cited by a stable name. -/

/-- **Canonical name.**  The trivial (all-`PUnit`/all-`True`) interpretation of
`VasiuICM.HodgeCoverTheory`. -/
noncomputable abbrev trivialHodgeCoverTheory : HodgeCoverTheory.{0} := trivialTheory

/-- **Canonical name.**  The good Hodge cover produced by the public Claim
5.9.5 endpoint in the trivial interpretation. -/
noncomputable abbrev trivialGoodHodgeCover :
    GoodHodgeCoverData trivialHodgeCoverTheory trivialDatum := trivialCover

/-- **Canonical name.**  The trivial interpretation of the residual preabelian
signature. -/
abbrev trivialPreabelianSourceData :
    CorrectedPreabelianSourceData trivialHodgeCoverTheory := trivialPreabelian

/-- **The trivial-model certificate.**  The *existing public* preabelian
endpoint `VasiuICM.preabelian_integralCanonicalModel_corrected_p_ge_5` is
invoked on the trivial interpretation, so its hypotheses are inhabited by an
interpretation in which every geometric word means `True`. -/
theorem trivial_preabelian_endpoint :
    CorrectedPreabelianIntegralCanonicalModelConclusion trivialPreabelianSourceData :=
  trivialModel_preabelian_endpoint

/-- **The certificate's content.**  Under the trivial interpretation the
conclusion of the public preabelian endpoint is definitionally the prime
inequality `5 ≤ 5` conjoined with four copies of `True`; it therefore carries no
information about integral canonical models. -/
theorem trivial_preabelian_endpoint_conclusion :
    CorrectedPreabelianIntegralCanonicalModelConclusion trivialPreabelianSourceData ↔
      (5 ≤ 5 ∧ True ∧ True ∧ True ∧ True) := Iff.rfl

/-! ## Registration with the gates

The trivial-model certificates below make Gate G1 enforce that the affected
endpoints may not be classified more strongly than `blueprint`. -/

attribute [moonenv_trivial_model VasiuICM.preabelian_integralCanonicalModel_corrected_p_ge_5]
  trivialModel_preabelian_endpoint

attribute [moonenv_trivial_model VasiuICM.preabelian_integralCanonicalModel_from_goodCover_p_ge_5]
  trivialModel_fromGoodCover_endpoint

attribute [moonenv_trivial_model VasiuICM.goodHodgeCover_classicalAdjoint]
  trivialModel_classicalAdjoint_endpoint

attribute [moonenv_trivial_model VasiuICM.goodHodgeCover_simpleFactors_to_product]
  trivialModel_productCover_endpoint

attribute
  [moonenv_trivial_model
    VasiuICM.preabelian_integralCanonicalModel_corrected_simpleClassical_p_ge_5]
  trivialModel_simpleClassical_endpoint

attribute [moonenv_trivial_model VasiuICM.DerivedCentreGeometry.vasiu_lemma_3_1_6]
  trivialModel_derivedCentre_endpoint

end Moonenv.TrivialModel
