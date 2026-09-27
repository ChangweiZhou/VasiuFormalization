import RequestProject.Concrete.GeneralLinearBaseChange
import RequestProject.Concrete.SplitTorusBaseChange
import RequestProject.Vasiu.ModularCurveAdjointDatum
import RequestProject.Vasiu.CanonicalShimuraModelComplexPoints
import RequestProject.Vasiu.ModularCurveSpecialPoints
import RequestProject.Vasiu.ModularCurveDerivedGroup
import RequestProject.Vasiu.ModularCurveGoodLattice
import RequestProject.Vasiu.ModularCurveShimuraDatum
import RequestProject.Vasiu.ModularCurveToricTarget
import RequestProject.Vasiu.ModularCurveToricTargetHodgeCompatibility
import RequestProject.Vasiu.StandardModularAdjointPrimeToPLevel
import RequestProject.Vasiu.StandardModularGroupModels
import RequestProject.Vasiu.StandardModularPGL2IntegralModel
import RequestProject.Vasiu.StandardModularGoodEmbedding
import RequestProject.Vasiu.StandardModularUnramifiedHyperspecial
import RequestProject.Vasiu.TargetMSpine
import RequestProject.Vasiu.ModularCurveSL2FaithfullyFlat

/-!
# Literal Shimura semantics for the modular curve

This module fixes the semantic vocabulary used by the modular `GL₂` candidate.
Its datum type, Shimura-pair predicates, datum maps, adjoint operation, and reflex
field are definitions on the already constructed Hodge morphisms and represented
groups.  In particular, the Shimura boundary supplied to the Target-M residual
carrier below is not chosen by its caller.
-/

namespace VasiuICM
namespace ModularCurveLiteralSemantics

/-- **The standard `SL₂ → PGL₂` central isogeny.**

Informal source: the central isogeny `G₁^der → G^der` of
`\begin{proposition}[Good Hodge cover]` (`prop:good-cover`) and
`\begin{theorem}[Vasiu's abelian type]` (`thm:abelian-main`) in
`Vasiu_integral_models_streamlined.tex`.  This used to be a caller-supplied
input on the modular production path; it is now the theorem
`ModularCurveSL2FaithfullyFlat.standardSL2AdjointCentralIsogeny`. -/
theorem standardDerivedCentralIsogeny :
    ModularCurveToricTarget.SGA3StandardSL2AdjointCentralIsogeny :=
  ModularCurveSL2FaithfullyFlat.standardSL2AdjointCentralIsogeny

/-- The two actual data on the modular route: the Hodge-type `GL₂` datum and
its represented adjoint quotient datum. -/
inductive Datum where
  | cover
  | adjoint
  | target
deriving DecidableEq

open ActualShimura

/-- Literal rank-two SV1 for an actual Deligne morphism, stated on the
represented infinitesimal adjoint action. -/
def SatisfiesSV1
    (h : AffineGroupHopf.Hom DeligneTorus.affineGroup
      ModularCurveShimura.realBaseChange) : Prop :=
  GL2DeligneAxioms.DeligneHodgeCondition
    (representedHodgeMatrix ModularCurveShimura.rationalGroup 2 h
      (AffineGroupHopf.Hom.id ModularCurveShimura.rationalGroup) :
        Matrix (Fin 2) (Fin 2) ℝ)

/-- Literal rank-two SV2 for an actual Deligne morphism. -/
def SatisfiesSV2
    (h : AffineGroupHopf.Hom DeligneTorus.affineGroup
      ModularCurveShimura.realBaseChange) : Prop :=
  GL2DeligneAxioms.IsCartanInvolution
    (representedHodgeMatrix ModularCurveShimura.rationalGroup 2 h
      (AffineGroupHopf.Hom.id ModularCurveShimura.rationalGroup) :
        Matrix (Fin 2) (Fin 2) ℝ)

/-- Literal SV3 for the unique rational adjoint factor of `GL₂`. -/
def SatisfiesSV3 : Prop :=
  GL2DeligneAxioms.HasNoCompactRationalFactor

/-- The three literal Deligne axioms for an actual modular Deligne morphism. -/
def IsModularShimuraMorphism
    (h : AffineGroupHopf.Hom DeligneTorus.affineGroup
      ModularCurveShimura.realBaseChange) : Prop :=
  SatisfiesSV1 h ∧ SatisfiesSV2 h ∧ SatisfiesSV3

theorem h_satisfies_literal_axioms :
    IsModularShimuraMorphism ModularCurveShimura.h :=
  ⟨ModularCurveShimura.shimuraDatum.hodgeCondition,
    ModularCurveShimura.shimuraDatum.cartanCondition,
    ModularCurveShimura.shimuraDatum.noCompactFactor⟩

/-- Separating witness: replacing the actual modular `h` by the trivial
Deligne morphism destroys SV2. -/
theorem trivialH_fails_literal_axioms :
    ¬ IsModularShimuraMorphism ModularCurveShimura.trivialH := by
  intro h
  exact GL2DeligneAxioms.scalarComplexStructure_not_isCartanInvolution
    (by
      simpa [SatisfiesSV2, ModularCurveShimura.representedHodgeMatrix_trivialH]
        using h.2.1)

/-- The concrete modular Shimura-pair predicate.  The adjoint clause records
the internally proved fppf quotient theorem and the constructed factorization
of the actual Hodge morphism through `GL₂ → PGL₂`.  No integral reductivity
claim is part of this predicate. -/
def IsShimuraPair (G : AffineGroupHopf ℚ) : Datum → Prop
  | .cover =>
      G = ModularCurveShimura.rationalGroup ∧
      Nonempty
        (StandardModularModelIdentification
          ModularCurveShimura.rationalGroup) ∧
      IsPolarizedWeightMinusOne 2
        (representedHodgeMatrix ModularCurveShimura.rationalGroup 2
          ModularCurveShimura.h
          (AffineGroupHopf.Hom.id ModularCurveShimura.rationalGroup))
        (standardSymplecticOn ℚ) ∧
      IsModularShimuraMorphism ModularCurveShimura.h
  | .adjoint =>
      G = ModularCurveShimura.adjointGroup ∧
      Nonempty GL2Adjoint.StandardAdjointQuotientFppfTheorem ∧
      ModularCurveShimura.adjointH =
        AffineGroupHopf.Hom.comp GL2Adjoint.adjointQuotientReal
          ModularCurveShimura.h ∧
      IsModularShimuraMorphism ModularCurveShimura.h
  | .target =>
      G = ModularCurveToricTarget.group ∧
      Nonempty
        (StandardModularModelIdentification ModularCurveToricTarget.group) ∧
      IsPolarizedWeightMinusOne 2
        (representedHodgeMatrix ModularCurveShimura.rationalGroup 2
          ModularCurveShimura.h
          (AffineGroupHopf.Hom.id ModularCurveShimura.rationalGroup))
        (standardSymplecticOn ℚ) ∧
      IsModularShimuraMorphism ModularCurveShimura.h ∧
      AffineGroupHopf.Hom.comp
          (AffineGroupHopf.directProductFst ModularCurveShimura.realBaseChange
            (AffineGroupHopf.multiplicativeGroup ℝ))
          ModularCurveToricTarget.h = ModularCurveShimura.h

/-- Hodge type is the literal modular cover datum. -/
def IsHodgeType (G : AffineGroupHopf ℚ) (X : Datum) : Prop :=
  IsShimuraPair G X ∧ X = .cover

/-- Adjoint abelian type is the literal represented adjoint datum together
with its actual central quotient presentation. -/
def IsAdjointAbelianType (G : AffineGroupHopf ℚ) (X : Datum) : Prop :=
  IsShimuraPair G X ∧ X = .adjoint ∧
    Nonempty GL2Adjoint.StandardAdjointQuotientFppfTheorem ∧
      AffineGroupHopf.Hom.IsCentralQuotient
        GL2Adjoint.centre GL2Adjoint.adjointQuotient

open ModularCurveToricTargetHodgeCompatibility

/-- The chosen real represented group attached to each literal modular
datum.  The toric target uses its explicit real direct-product realization;
the other two are literal real base changes. -/
noncomputable def datumRealGroup : Datum → AffineGroupHopf ℝ
  | .cover => ModularCurveShimura.realBaseChange
  | .adjoint => ModularCurveShimura.adjointGroup.baseChange ℝ
  | .target => ModularCurveToricTarget.realGroup

/-- The actual Deligne morphism attached to each literal modular datum. -/
noncomputable def datumHodge :
    (X : Datum) →
      AffineGroupHopf.Hom DeligneTorus.affineGroup (datumRealGroup X)
  | .cover => ModularCurveShimura.h
  | .adjoint => ModularCurveShimura.adjointH
  | .target => ModularCurveToricTarget.h

/-- A map of literal modular data is represented after real base change by
an actual morphism commuting with the actual Deligne morphisms.  The
realization includes coordinate equivalences and the pointwise base-change
diagram, so it does not use `HEq` to tag a rational map with an intended
constant. -/
def MapsDatum {G₁ G₂ : AffineGroupHopf ℚ}
    (f : AffineGroupHopf.Hom G₁ G₂) : Datum → Datum → Prop
  | .cover, .cover => Nonempty (HodgeMapRealization f
      (datumRealGroup .cover) (datumRealGroup .cover)
      (datumHodge .cover) (datumHodge .cover))
  | .cover, .adjoint => Nonempty (HodgeMapRealization f
      (datumRealGroup .cover) (datumRealGroup .adjoint)
      (datumHodge .cover) (datumHodge .adjoint))
  | .adjoint, .cover => False
  | .adjoint, .adjoint => Nonempty (HodgeMapRealization f
      (datumRealGroup .adjoint) (datumRealGroup .adjoint)
      (datumHodge .adjoint) (datumHodge .adjoint))
  | .cover, .target => False
  | .adjoint, .target => False
  | .target, .cover => Nonempty (HodgeMapRealization f
      (datumRealGroup .target) (datumRealGroup .cover)
      (datumHodge .target) (datumHodge .cover))
  | .target, .adjoint => Nonempty (HodgeMapRealization f
      (datumRealGroup .target) (datumRealGroup .adjoint)
      (datumHodge .target) (datumHodge .adjoint))
  | .target, .target => Nonempty (HodgeMapRealization f
      (datumRealGroup .target) (datumRealGroup .target)
      (datumHodge .target) (datumHodge .target))

def adjointDatum : Datum → Datum
  | .cover => .adjoint
  | .adjoint => .adjoint
  | .target => .adjoint

/-- The actual reflex field computed from the Galois stabilizer of the
cocharacter extracted from the constructed `h`. -/
noncomputable def reflexField (_ : Datum) : ReflexNumberField :=
  ModularCurveShimura.adjointReflexField

noncomputable def toricReflexField (_ : Datum) : ReflexNumberField :=
  ReflexNumberField.rat

/-- The internally constructed modular Shimura semantic boundary. -/
noncomputable def boundary : ShimuraDatumBoundary where
  Datum := Datum
  IsShimuraPair := IsShimuraPair
  IsAdjointAbelianType := IsAdjointAbelianType
  IsHodgeType := IsHodgeType
  MapsDatum := @MapsDatum
  adjointDatum := adjointDatum
  reflexField := reflexField
  toricReflexField := toricReflexField

theorem cover_isShimuraPair :
    boundary.IsShimuraPair ModularCurveShimura.rationalGroup .cover :=
  ⟨rfl,
    ⟨StandardModularModelIdentification.generalLinearTwo ℚ⟩,
    ModularCurveShimura.shimuraDatum.polarized, h_satisfies_literal_axioms⟩

theorem cover_isHodgeType :
    boundary.IsHodgeType ModularCurveShimura.rationalGroup .cover :=
  ⟨cover_isShimuraPair, rfl⟩

theorem quotient_mapsDatum :
    boundary.MapsDatum GL2Adjoint.adjointQuotient .cover .adjoint :=
  ⟨{
    sourceCoordEquiv := BialgEquiv.refl ℝ _
    targetCoordEquiv := BialgEquiv.refl ℝ _
    realMap := GL2Adjoint.adjointQuotient.baseChange ℝ
    realMap_commutes := ModularCurveShimura.adjointH_factorization.symm
    baseChange_compatible := fun _ => rfl }⟩

theorem adjoint_isShimuraPair :
    boundary.IsShimuraPair ModularCurveShimura.adjointGroup .adjoint :=
  ⟨rfl, ⟨GL2Adjoint.standardAdjointQuotientFppfTheorem⟩,
    ModularCurveShimura.adjointH_factorization, h_satisfies_literal_axioms⟩

theorem adjoint_isAdjointAbelianType :
    boundary.IsAdjointAbelianType ModularCurveShimura.adjointGroup .adjoint :=
  ⟨adjoint_isShimuraPair, rfl,
    ⟨GL2Adjoint.standardAdjointQuotientFppfTheorem⟩,
    ModularCurveShimura.adjointGroup_isCentralQuotient⟩

/-- The distinct toric target has literal modular Shimura semantics. Its
represented group is structurally identified with the fixed standard
`GL₂ x G_m` model, its Deligne morphism is the constructed product morphism,
and its projection is the actual modular `h`. -/
theorem target_isShimuraPair :
    boundary.IsShimuraPair ModularCurveToricTarget.group .target :=
  ⟨rfl,
    ⟨StandardModularModelIdentification.generalLinearTwoTimesMultiplicative ℚ⟩,
    ModularCurveShimura.shimuraDatum.polarized,
    h_satisfies_literal_axioms,
    ModularCurveToricTarget.h_projects_to_modular_h⟩

theorem targetToCover_mapsDatum :
    boundary.MapsDatum ModularCurveToricTarget.toCover .target .cover :=
  ⟨{
    sourceCoordEquiv := targetRealBaseChangeCoordEquiv
    targetCoordEquiv := BialgEquiv.refl ℝ _
    realMap := AffineGroupHopf.directProductFst ModularCurveShimura.realBaseChange
      (AffineGroupHopf.multiplicativeGroup ℝ)
    realMap_commutes := ModularCurveToricTarget.h_projects_to_modular_h
    baseChange_compatible := fun x =>
      DFunLike.congr_fun targetRealComparison_toCover x }⟩

theorem targetToAdjoint_mapsDatum :
    boundary.MapsDatum ModularCurveToricTarget.toAdjoint .target .adjoint :=
  ⟨{
    sourceCoordEquiv := targetRealBaseChangeCoordEquiv
    targetCoordEquiv := BialgEquiv.refl ℝ _
    realMap := AffineGroupHopf.Hom.comp
      (GL2Adjoint.adjointQuotient.baseChange ℝ)
      (AffineGroupHopf.directProductFst ModularCurveShimura.realBaseChange
        (AffineGroupHopf.multiplicativeGroup ℝ))
    realMap_commutes := by
      change AffineGroupHopf.Hom.comp
          (AffineGroupHopf.Hom.comp
            (GL2Adjoint.adjointQuotient.baseChange ℝ)
            (AffineGroupHopf.directProductFst
              ModularCurveShimura.realBaseChange
              (AffineGroupHopf.multiplicativeGroup ℝ)))
          ModularCurveToricTarget.h = ModularCurveShimura.adjointH
      rw [AffineGroupHopf.Hom.comp_assoc]
      rw [ModularCurveToricTarget.h_projects_to_modular_h]
      exact ModularCurveShimura.adjointH_factorization.symm
    baseChange_compatible := fun x =>
      DFunLike.congr_fun targetRealComparison_toAdjoint x }⟩

/-- The represented modular adjoint datum as an actual semantic object.  This
construction uses the literal SV predicates, represented `PGL₂`, constructed
quotient, and computed reflex-field operation above.  It does not require a
good Hodge cover or the later universal derived-isogeny family. -/
noncomputable def actualAdjointDatum : ActualShimuraDatum where
  boundary := boundary
  group := ModularCurveShimura.adjointGroup
  datum := .adjoint
  isShimuraPair := adjoint_isShimuraPair
  isAdjointAbelianType := adjoint_isAdjointAbelianType

theorem reflexField_eq_rat (X : Datum) :
    boundary.reflexField X = ReflexNumberField.rat :=
  ModularCurveShimura.adjointReflexField_eq_rat

/-- The ring of integers of the actual modular reflex field `ℚ`, identified
with `ℤ`.  The first equivalence identifies the bottom intermediate field of
the fixed algebraic closure with `ℚ`; the second is the standard computation
`𝓞_ℚ = ℤ`. -/
noncomputable def ratReflexRingEquiv :
    NumberField.RingOfIntegers ReflexNumberField.rat.field ≃+* ℤ :=
  (NumberField.RingOfIntegers.mapRingEquiv
      (IntermediateField.botEquiv ℚ (AlgebraicClosure ℚ)).toRingEquiv).trans
    Rat.ringOfIntegersEquiv

/-- The actual prime of the modular reflex field above the rational prime
`p`.  It is the pullback of `(p) ⊂ ℤ` under `𝓞_ℚ ≃ ℤ`, transported along the
proved equality `E(G^ad,X^ad) = ℚ`. -/
noncomputable def basePrime (p : ℕ) (hp : p.Prime) :
    ReflexPrimeDatum (boundary.reflexField (.adjoint)) := by
  rw [reflexField_eq_rat]
  exact
    { prime := Ideal.comap ratReflexRingEquiv.toRingHom (intPrimeIdeal p hp)
      isPrime :=
        (intPrimeIdeal_isPrime p hp).comap ratReflexRingEquiv.toRingHom }

/-- The modular specialization of the public Target-M residual boundary.  Its
Shimura semantics are the fixed construction above; callers choose only the
still-open good-embedding boundary. -/
noncomputable def targetMResidualBoundary
    (E : GoodEmbeddingBoundary) : TargetMResidualBoundary :=
  TargetMResidualBoundary.ofActual actualAdjointDatum E

@[simp] theorem targetMResidualBoundary_shimuraDatum
    (E : GoodEmbeddingBoundary) :
    (targetMResidualBoundary E).shimuraDatum = boundary := rfl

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

/-! ## Direct modular preabelian-transfer supplier -/

open CategoryTheory

/-- Construct the preabelian transfer carrier for the distinct modular toric
target while fixing every presently constructed semantic field internally.

The standard `SL₂ → PGL₂` central isogeny is no longer a caller input: it is
the proved theorem `standardDerivedCentralIsogeny`, and callers do not state
the later target-ordered conclusion either.
The remaining explicit inputs include the still-open genuine reductivity
bridge and the R1D/GST canonical-model package.  Rational, adjoint-integral,
and target-integral models and all three level containments are constructed
internally. -/
noncomputable def correctedPreabelianTransferData
    {p : ℕ} {hp : p.Prime}
    (B : ModelGeometryBoundary boundary)
    (five_le_p : 5 ≤ p)
    (baseModel : IntegralModelScheme (basePrime p hp).localRing)
    (baseModel_isICM : B.IsIntegralCanonicalModel
      ModularCurveShimura.adjointGroup
      (standardModularAdjointPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) baseModel)
    (baseTower : FiniteLevelTower (basePrime p hp).localRing baseModel)
    (coverModel : IntegralModelScheme (basePrime p hp).localRing)
    (coverGenericToBaseModel : GenericToModelMap
      (B.genericShimuraVariety ModularCurveShimura.rationalGroup
        (standardModularCoverPrimeToPFiniteAdelicLevel p hp
          (ModularPrincipalLevelIndex.three p hp five_le_p))
        (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp)).carrier
      baseModel.carrier)
    (coverNormalization : coverModel.carrier ⟶ baseModel.carrier)
    (coverNormalization_over :
      coverNormalization ≫ baseModel.structureMorphism =
        coverModel.structureMorphism)
    (coverNormalization_isNormalization :
      SchemeNormalization.IsNormalizationOfIn coverGenericToBaseModel.hom
        coverNormalization)
    (coverModel_proEtale :
      ProEtale.IsVasiuProEtaleCover coverNormalization)
    (coverModel_isICM : B.IsIntegralCanonicalModel
      ModularCurveShimura.rationalGroup
      (standardModularCoverPrimeToPFiniteAdelicLevel p hp
        (ModularPrincipalLevelIndex.three p hp five_le_p))
      (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp) coverModel) :
    CorrectedPreabelianTransferData p hp boundary
      StandardModularGoodEmbedding.rankTwoBoundary B where
  hodgeCover := correctedGoodHodgeCoverSourceData five_le_p
  targetGroup := ModularCurveToricTarget.group
  targetDatum := .target
  targetIsShimuraPair := target_isShimuraPair
  targetToBase := ModularCurveToricTarget.toAdjoint
  targetToBase_mapsDatum := targetToAdjoint_mapsDatum
  coverDerivedEmbedding := ModularCurveToricTarget.coverDerivedEmbedding
  coverDerivedEmbedding_isClosedImmersion :=
    ModularCurveToricTarget.coverDerivedEmbedding_surjective
  coverDerivedToBase_isCentralIsogeny :=
    ModularCurveToricTarget.targetCoverDerivedToAdjoint_isCentralIsogeny
      standardDerivedCentralIsogeny
  targetIntegralModel :=
    standardTargetIntegralModel p hp
  targetIntegralModel_isUnramifiedAtP := by
    simpa [IntegralModelAtP.IsUnramified, standardTargetIntegralModel,
      StandardModularUnramifiedHyperspecial.ExactTargetIsUnramifiedAtP] using
      StandardModularUnramifiedHyperspecial.exactTarget_isUnramifiedAtP p hp
  targetPAdicLevel := fixedTargetPAdicLevel p hp
  targetPAdicLevel_isHyperspecial := by
    rfl
  targetAwayFromPLevel := toricTargetPrimeToPAwayFromPLevel p hp
    (ModularPrincipalLevelIndex.three p hp five_le_p)
  targetFiniteAdelicLevel := toricTargetPrimeToPFiniteAdelicLevel p hp
    (ModularPrincipalLevelIndex.three p hp five_le_p)
  targetToBasePAdicLevelCompatibility := by
    simpa [ModularCurveToricTarget.toAdjoint] using
      PAdicLevel.mapsTo_comp (fixedTargetPAdicLevel p hp)
        (fixedCoverPAdicLevel p hp)
        (standardModularAdjointPAdicLevel p hp)
        ModularCurveToricTarget.toCover
        GL2Adjoint.adjointQuotient
        (fixedTargetPAdicLevel_mapsTo_cover p hp)
        (standardModularCoverPAdicLevel_mapsTo_adjoint p hp)
  targetToBaseAwayFromPLevelCompatibility :=
    toricTargetPrimeToPAwayFromPLevel_mapsTo_adjoint p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p)
  targetToBaseFiniteAdelicLevelCompatibility :=
    toricTargetPrimeToPFiniteAdelicLevel_mapsTo_adjoint p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p)
  targetToCover := ModularCurveToricTarget.toCover
  targetToCover_mapsDatum := targetToCover_mapsDatum
  targetToCover_coverDerivedEmbedding_commutes :=
    ModularCurveToricTarget.toCover_comp_coverDerivedEmbedding
  targetToCoverPAdicLevelCompatibility :=
    fixedTargetPAdicLevel_mapsTo_cover p hp
  targetToCoverAwayFromPLevelCompatibility :=
    toricTargetPrimeToPAwayFromPLevel_mapsTo_cover p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p)
  targetToCoverFiniteAdelicLevelCompatibility :=
    toricTargetPrimeToPFiniteAdelicLevel_mapsTo_cover p hp
      (ModularPrincipalLevelIndex.three p hp five_le_p)
  toricReflexField_le_adjoint := by
    rw [reflexField_eq_rat]
    change ReflexNumberField.rat.field ≤ ReflexNumberField.rat.field
    exact le_rfl
  baseReflexField_le := le_rfl
  basePrime := basePrime p hp
  baseModel := baseModel
  baseGenericIso := Classical.choose baseModel_isICM
  baseModel_isSmoothIntegralModel :=
    (Classical.choose_spec baseModel_isICM).toIsSmoothIntegralModel
  baseModel_allLevelEP := ⟨ICMGeometry.AllLevelCoverWithEP.ofHasExtensionProperty
    (Classical.choose_spec baseModel_isICM).extensionProperty⟩
  baseTower := baseTower
  coverModel := coverModel
  coverGenericToBaseModel := coverGenericToBaseModel
  coverNormalization := coverNormalization
  coverNormalization_over := coverNormalization_over
  coverNormalization_isNormalization := coverNormalization_isNormalization
  coverModel_proEtale := coverModel_proEtale
  coverGenericIso := Classical.choose coverModel_isICM
  coverModel_isSmoothIntegralModel :=
    (Classical.choose_spec coverModel_isICM).toIsSmoothIntegralModel
  coverAllLevel := ICMGeometry.AllLevelCoverWithEP.ofHasExtensionProperty
    (Classical.choose_spec coverModel_isICM).extensionProperty
  coverAllLevel_healthy := by
    refine ICMGeometry.HealthyRegularTestClass.healthy_of_smooth _ _ ?_
    change AlgebraicGeometry.Smooth (𝟙 _ ≫ _)
    rw [Category.id_comp]
    exact (Classical.choose_spec coverModel_isICM).smooth
  coverAllLevel_integral := by
    change AlgebraicGeometry.IsIntegralHom (𝟙 _)
    infer_instance

end ModularCurveLiteralSemantics
end VasiuICM
