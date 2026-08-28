import RequestProject.Concrete.GeneralLinearBaseChange
import RequestProject.Concrete.SplitTorusBaseChange
import RequestProject.Vasiu.ModularCurveAdjointDatum
import RequestProject.Vasiu.CanonicalShimuraModelComplexPoints
import RequestProject.Vasiu.ModularCurveSpecialPoints
import RequestProject.Vasiu.ModularCurveDerivedGroup
import RequestProject.Vasiu.ModularCurveGoodLattice
import RequestProject.Vasiu.ModularCurveShimuraDatum
import RequestProject.Vasiu.ModularCurveToricTarget
import RequestProject.Vasiu.GL2SplitReductive
import RequestProject.Vasiu.GL2TimesGmSplitReductive
import RequestProject.Vasiu.StandardModularPGL2SplitReductive
import RequestProject.Vasiu.StandardModularAdjointLevels
import RequestProject.Vasiu.StandardModularGroupModels
import RequestProject.Vasiu.StandardModularPGL2IntegralModel
import RequestProject.Vasiu.TargetMSpine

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

/-- The concrete modular Shimura-pair predicate.  The adjoint clause is
indexed by the exact fppf quotient input and by the constructed factorization
of the actual Hodge morphism through `GL₂ → PGL₂`; reductivity is proved
directly from the represented split root datum. -/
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
      AffineGroupHopf.IsReductive ModularCurveShimura.adjointGroup ∧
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

def IsAbelianType (G : AffineGroupHopf ℚ) (X : Datum) : Prop :=
  IsHodgeType G X ∨ IsAdjointAbelianType G X

/-- Datum maps are fixed by the constructed identity and quotient morphisms.
The nonidentity case additionally requires the proved Hodge-factorization
equation. -/
def MapsDatum {G₁ G₂ : AffineGroupHopf ℚ}
    (f : AffineGroupHopf.Hom G₁ G₂) : Datum → Datum → Prop
  | .cover, .cover =>
      HEq f (AffineGroupHopf.Hom.id ModularCurveShimura.rationalGroup)
  | .cover, .adjoint =>
      HEq f GL2Adjoint.adjointQuotient ∧
      ModularCurveShimura.adjointH =
        AffineGroupHopf.Hom.comp GL2Adjoint.adjointQuotientReal
          ModularCurveShimura.h
  | .adjoint, .cover => False
  | .adjoint, .adjoint =>
      HEq f (AffineGroupHopf.Hom.id ModularCurveShimura.adjointGroup)
  | .cover, .target => False
  | .adjoint, .target => False
  | .target, .cover => HEq f ModularCurveToricTarget.toCover
  | .target, .adjoint =>
      HEq f ModularCurveToricTarget.toAdjoint ∧
      ModularCurveShimura.adjointH =
        AffineGroupHopf.Hom.comp GL2Adjoint.adjointQuotientReal
          ModularCurveShimura.h
  | .target, .target =>
      HEq f (AffineGroupHopf.Hom.id ModularCurveToricTarget.group)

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
  IsAbelianType := IsAbelianType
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
  ⟨HEq.rfl, ModularCurveShimura.adjointH_factorization⟩

theorem adjoint_isShimuraPair
    (T : GL2Adjoint.StandardAdjointQuotientFppfTheorem) :
    boundary.IsShimuraPair ModularCurveShimura.adjointGroup .adjoint :=
  ⟨rfl, ⟨T⟩, GL2Adjoint.pgl2_isReductive_explicit,
    ModularCurveShimura.adjointH_factorization, h_satisfies_literal_axioms⟩

theorem adjoint_isAdjointAbelianType
    (T : GL2Adjoint.StandardAdjointQuotientFppfTheorem) :
    boundary.IsAdjointAbelianType ModularCurveShimura.adjointGroup .adjoint :=
  ⟨adjoint_isShimuraPair T, rfl, ⟨T⟩,
    ModularCurveShimura.adjointGroup_isCentralQuotient T⟩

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
  HEq.rfl

theorem targetToAdjoint_mapsDatum :
    boundary.MapsDatum ModularCurveToricTarget.toAdjoint .target .adjoint :=
  ⟨HEq.rfl, ModularCurveShimura.adjointH_factorization⟩

/-- The represented modular adjoint datum as an actual semantic object.  This
construction uses the literal SV predicates, represented `PGL₂`, constructed
quotient, and computed reflex-field operation above.  It does not require a
good Hodge cover or the later universal derived-isogeny family. -/
noncomputable def actualAdjointDatum
    (T : GL2Adjoint.StandardAdjointQuotientFppfTheorem) :
    ActualShimuraDatum where
  boundary := boundary
  group := ModularCurveShimura.adjointGroup
  datum := .adjoint
  isShimuraPair := adjoint_isShimuraPair T
  isAdjointAbelianType := adjoint_isAdjointAbelianType T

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
    (T : GL2Adjoint.StandardAdjointQuotientFppfTheorem)
    (E : GoodEmbeddingBoundary) : TargetMResidualBoundary :=
  TargetMResidualBoundary.ofActual (actualAdjointDatum T) E

@[simp] theorem targetMResidualBoundary_shimuraDatum
    (T : GL2Adjoint.StandardAdjointQuotientFppfTheorem)
    (E : GoodEmbeddingBoundary) :
    (targetMResidualBoundary T E).shimuraDatum = boundary := rfl

/-! ## Direct modular good-Hodge-cover supplier -/

noncomputable local instance integralGL2Hopf (p : ℕ) (hp : p.Prime) :
    HopfAlgebra (IntLocalizedAt p hp)
      (GeneralLinearCoordinate.Coordinate (Fin 2) (IntLocalizedAt p hp)) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) (IntLocalizedAt p hp)

noncomputable local instance rationalGL2Hopf :
    HopfAlgebra ℚ (GeneralLinearCoordinate.Coordinate (Fin 2) ℚ) :=
  GeneralLinearCoordinate.hopfAlgebra (Fin 2) ℚ

/-- **SGA 3, Exposé XXII §1.13 and Exposé XXIII §3.5:** the standard
split general linear group of rank two is reductive.  This is the narrow
actual-object source statement retained by the translation-complete route;
it contains no chosen integral model, Shimura variety, or transfer
conclusion. -/
def SGA3StandardGL2Reductivity (p : ℕ) (hp : p.Prime) : Prop :=
  AffineGroupHopf.IsReductive
    (GeneralLinearCoordinate.affineGroup (Fin 2) (IntLocalizedAt p hp))

/-- The split-root datum and big-cell density proof for `GL₂` work over every
commutative domain, hence in particular over the actual local base
`ℤ_(p)`.  This discharges the former SGA 3 source input for the cover model. -/
theorem standardGL2IntegralReductivity (p : ℕ) (hp : p.Prime) :
    SGA3StandardGL2Reductivity p hp :=
  GL2SplitReductive.isReductive (R := IntLocalizedAt p hp)

/-- The actual standard `GL₂/ℤ_(p)` integral model of the represented
rational modular group.  Its generic-fibre comparison is the inverse of the
constructed general-linear base-change equivalence. -/
noncomputable def standardCoverIntegralModel
    (p : ℕ) (hp : p.Prime)
    (hred : SGA3StandardGL2Reductivity p hp) :
    IntegralModelAtP p hp ModularCurveShimura.rationalGroup where
  model := GeneralLinearCoordinate.affineGroup (Fin 2) (IntLocalizedAt p hp)
  modelReductive := hred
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
    (p : ℕ) (hp : p.Prime)
    (coverIntegralReductivity : SGA3StandardGL2Reductivity p hp) :
    AffineGroupHopf (IntLocalizedAt p hp) :=
  AffineGroupHopf.directProduct
    (standardCoverIntegralModel p hp coverIntegralReductivity).model
    (AffineGroupHopf.multiplicativeGroup (IntLocalizedAt p hp))

/-- The standard target integral group is split reductive.  The rank-three
torus, the lifted `GL₂` root subgroups, and their generation of the full
product are constructed in `GL2TimesGmSplitReductive`. -/
theorem standardTargetIntegralReductivity (p : ℕ) (hp : p.Prime) :
    AffineGroupHopf.IsReductive
      (standardTargetIntegralGroup p hp
        (standardGL2IntegralReductivity p hp)) := by
  change AffineGroupHopf.IsReductive
    (AffineGroupHopf.prod
      (GeneralLinearCoordinate.affineGroup (Fin 2) (IntLocalizedAt p hp))
      (AffineGroupHopf.multiplicativeGroup (IntLocalizedAt p hp)))
  exact GL2TimesGmSplitReductive.isReductive
    (R := IntLocalizedAt p hp)

/-- Base change of the fixed integral product is the represented rational
target, using the general-linear and Laurent-coordinate comparisons on the two
factors. -/
noncomputable def standardTargetGenericFibreEquiv
    (p : ℕ) (hp : p.Prime)
    (coverIntegralReductivity : SGA3StandardGL2Reductivity p hp) :
    ((standardTargetIntegralGroup p hp
      coverIntegralReductivity).baseChange ℚ).Coord ≃ₐc[ℚ]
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
    (p : ℕ) (hp : p.Prime)
    (coverIntegralReductivity : SGA3StandardGL2Reductivity p hp)
    (targetIntegralReductivity :
      AffineGroupHopf.IsReductive
        (standardTargetIntegralGroup p hp coverIntegralReductivity)) :
    IntegralModelAtP p hp ModularCurveToricTarget.group where
  model := standardTargetIntegralGroup p hp coverIntegralReductivity
  modelReductive := targetIntegralReductivity
  genericFibreComparison :=
    (standardTargetGenericFibreEquiv p hp
      coverIntegralReductivity).symm.toBialgHom
  genericFibreComparison_isIso :=
    (standardTargetGenericFibreEquiv p hp
      coverIntegralReductivity).symm.bijective

/-- The first projection of the fixed product exists integrally. -/
noncomputable def standardTargetIntegralToCover
    (p : ℕ) (hp : p.Prime)
    (coverIntegralReductivity : SGA3StandardGL2Reductivity p hp) :
    AffineGroupHopf.Hom
      (standardTargetIntegralGroup p hp coverIntegralReductivity)
      (standardCoverIntegralModel p hp coverIntegralReductivity).model :=
  AffineGroupHopf.directProductFst _ _

/-- The integral first projection specializes to the constructed rational
projection `GL₂ × Gₘ → GL₂`. -/
theorem standardTargetIntegralToCover_genericFibre
    (p : ℕ) (hp : p.Prime)
    (coverIntegralReductivity : SGA3StandardGL2Reductivity p hp)
    (targetIntegralReductivity :
      AffineGroupHopf.IsReductive
        (standardTargetIntegralGroup p hp coverIntegralReductivity)) :
    AffineGroupHopf.Hom.comp
        (standardCoverIntegralModel p hp
          coverIntegralReductivity).genericFibreComparison
        ((standardTargetIntegralToCover p hp
          coverIntegralReductivity).baseChange ℚ) =
      AffineGroupHopf.Hom.comp ModularCurveToricTarget.toCover
        (standardTargetIntegralModel p hp coverIntegralReductivity
          targetIntegralReductivity).genericFibreComparison := by
  apply AffineGroupHopf.Hom.ext
  intro x
  have h :
      AlgHomClass.toAlgHom (AffineGroupHopf.Hom.comp
          (standardCoverIntegralModel p hp
            coverIntegralReductivity).genericFibreComparison
          ((standardTargetIntegralToCover p hp
            coverIntegralReductivity).baseChange ℚ)) =
        AlgHomClass.toAlgHom (AffineGroupHopf.Hom.comp
          ModularCurveToricTarget.toCover
          (standardTargetIntegralModel p hp coverIntegralReductivity
            targetIntegralReductivity).genericFibreComparison) := by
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
      ((standardTargetIntegralToCover p hp
        coverIntegralReductivity).baseChange ℚ)
          ((GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
            (Fin 2) (IntLocalizedAt p hp) ℚ).symm
              (GeneralLinearCoordinate.entry (Fin 2) ℚ i j)) =
        (standardTargetGenericFibreEquiv p hp
          coverIntegralReductivity).symm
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
        (standardTargetGenericFibreEquiv p hp
          coverIntegralReductivity).symm
          (GeneralLinearCoordinate.entry (Fin 2) ℚ i j ⊗ₜ[ℚ]
            (1 : LaurentPolynomial ℚ))
    apply (standardTargetGenericFibreEquiv p hp
      coverIntegralReductivity).injective
    change
      standardTargetGenericFibreEquiv p hp coverIntegralReductivity
          ((1 : ℚ) ⊗ₜ[IntLocalizedAt p hp]
            (GeneralLinearCoordinate.entry (Fin 2)
                (IntLocalizedAt p hp) i j ⊗ₜ[IntLocalizedAt p hp]
              (1 : LaurentPolynomial (IntLocalizedAt p hp)))) =
        standardTargetGenericFibreEquiv p hp coverIntegralReductivity
          ((standardTargetGenericFibreEquiv p hp
            coverIntegralReductivity).symm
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

/-- The named split-reductivity proposition for the actual fixed integral
adjoint image constructed in `StandardModularPGL2IntegralModel`. -/
def SGA3StandardPGL2IntegralReductivity
    (p : ℕ) (hp : p.Prime) : Prop :=
  AffineGroupHopf.IsReductive
    (GL2AdjointIntegralModel.integralPGL2 p hp)

/-- The fixed integral `PGL₂/ℤ_(p)` is split reductive.  Its rank-one torus,
root subgroups and generation theorem are constructed in
`StandardModularPGL2SplitReductive`; no source assumption remains here. -/
theorem standardPGL2IntegralReductivity (p : ℕ) (hp : p.Prime) :
    SGA3StandardPGL2IntegralReductivity p hp :=
  StandardModularPGL2SplitReductive.isReductive p hp

/-- The standard modular adjoint integral model on the fixed constructed
`PGL₂/ℤ_(p)` carrier. -/
noncomputable def standardAdjointIntegralModel
    (p : ℕ) (hp : p.Prime)
    (h : SGA3StandardPGL2IntegralReductivity p hp) :
    IntegralModelAtP p hp ModularCurveShimura.adjointGroup where
  model := GL2AdjointIntegralModel.integralPGL2 p hp
  modelReductive := h
  genericFibreComparison :=
    (GL2AdjointIntegralModel.integralPGL2GenericFibreEquiv p hp).symm.toBialgHom
  genericFibreComparison_isIso :=
    (GL2AdjointIntegralModel.integralPGL2GenericFibreEquiv p hp).symm.bijective

/-- The constructed integral central-quotient morphism. -/
noncomputable def standardIntegralAdjointQuotient
    (p : ℕ) (hp : p.Prime)
    (coverReductive : SGA3StandardGL2Reductivity p hp)
    (h : SGA3StandardPGL2IntegralReductivity p hp) :
    AffineGroupHopf.Hom
      (standardCoverIntegralModel p hp coverReductive).model
      (standardAdjointIntegralModel p hp h).model :=
  GL2AdjointIntegralModel.integralAdjointQuotient p hp

/-- The integral quotient specializes to the constructed rational adjoint
quotient under the two generic-fibre comparisons. -/
theorem standardIntegralAdjointQuotient_genericFibre
    (p : ℕ) (hp : p.Prime)
    (coverReductive : SGA3StandardGL2Reductivity p hp)
    (h : SGA3StandardPGL2IntegralReductivity p hp) :
    AffineGroupHopf.Hom.comp
        (standardAdjointIntegralModel p hp h).genericFibreComparison
        ((standardIntegralAdjointQuotient p hp coverReductive h).baseChange ℚ) =
      AffineGroupHopf.Hom.comp GL2Adjoint.adjointQuotient
        (standardCoverIntegralModel p hp coverReductive).genericFibreComparison := by
  exact GL2AdjointIntegralModel.integralAdjointQuotient_genericFibre p hp

/-- Reductivity of the rational generic fibre, transported from the already
proved rational `PGL₂` theorem along the constructed comparison. -/
theorem standardAdjointIntegralModel_genericFibreReductive
    (p : ℕ) (hp : p.Prime)
    (h : SGA3StandardPGL2IntegralReductivity p hp) :
    AffineGroupHopf.IsReductive
      ((standardAdjointIntegralModel p hp h).model.baseChange ℚ) :=
  GL2Adjoint.pgl2_isReductive_explicit.transport
    (GL2AdjointIntegralModel.integralPGL2GenericFibreEquiv p hp).symm

/-- The standard integral quotient carries the standard `GL₂` hyperspecial
level into the standard `PGL₂` hyperspecial level.  This is derived from the
integral morphism and its generic-fibre square, not retained as source data. -/
theorem standardLevelCompatibility
    (p : ℕ) (hp : p.Prime)
    (coverReductive : SGA3StandardGL2Reductivity p hp)
    (h : SGA3StandardPGL2IntegralReductivity p hp) :
    (standardCoverIntegralModel p hp coverReductive).rationalIntegralLevel.map
        (AffineGroupHopf.Hom.pointsMap (A := ℚ) GL2Adjoint.adjointQuotient) ≤
      (standardAdjointIntegralModel p hp h).rationalIntegralLevel :=
  IntegralModelAtP.map_rationalIntegralLevel_le
    (standardCoverIntegralModel p hp coverReductive)
    (standardAdjointIntegralModel p hp h)
    (standardIntegralAdjointQuotient p hp coverReductive h)
    GL2Adjoint.adjointQuotient
    (standardIntegralAdjointQuotient_genericFibre p hp coverReductive h)

/-- The composite of the integral product projection with the standard
integral `GL₂ → PGL₂` quotient. -/
noncomputable def standardTargetIntegralToAdjoint
    (p : ℕ) (hp : p.Prime)
    (coverIntegralReductivity : SGA3StandardGL2Reductivity p hp)
    (adjointIntegralReductivity :
      SGA3StandardPGL2IntegralReductivity p hp) :
    AffineGroupHopf.Hom
      (standardTargetIntegralGroup p hp coverIntegralReductivity)
      (standardAdjointIntegralModel p hp adjointIntegralReductivity).model :=
  AffineGroupHopf.Hom.comp
    (standardIntegralAdjointQuotient p hp coverIntegralReductivity
      adjointIntegralReductivity)
    (standardTargetIntegralToCover p hp coverIntegralReductivity)

/-- The integral target-to-adjoint morphism specializes to the constructed
rational composite `GL₂ × Gₘ → GL₂ → PGL₂`. -/
theorem standardTargetIntegralToAdjoint_genericFibre
    (p : ℕ) (hp : p.Prime)
    (coverIntegralReductivity : SGA3StandardGL2Reductivity p hp)
    (adjointIntegralReductivity :
      SGA3StandardPGL2IntegralReductivity p hp)
    (targetIntegralReductivity :
      AffineGroupHopf.IsReductive
        (standardTargetIntegralGroup p hp coverIntegralReductivity)) :
    AffineGroupHopf.Hom.comp
        (standardAdjointIntegralModel p hp
          adjointIntegralReductivity).genericFibreComparison
        ((standardTargetIntegralToAdjoint p hp coverIntegralReductivity
          adjointIntegralReductivity).baseChange ℚ) =
      AffineGroupHopf.Hom.comp ModularCurveToricTarget.toAdjoint
        (standardTargetIntegralModel p hp coverIntegralReductivity
          targetIntegralReductivity).genericFibreComparison := by
  rw [standardTargetIntegralToAdjoint, AffineGroupHopf.Hom.comp_baseChange]
  rw [← AffineGroupHopf.Hom.comp_assoc]
  rw [standardIntegralAdjointQuotient_genericFibre]
  rw [AffineGroupHopf.Hom.comp_assoc]
  rw [standardTargetIntegralToCover_genericFibre]
  rw [← AffineGroupHopf.Hom.comp_assoc]
  rfl

/-- The fixed target hyperspecial level maps into the standard cover level;
this is derived from the actual integral first projection. -/
theorem standardTargetToCoverLevelCompatibility
    (p : ℕ) (hp : p.Prime)
    (coverIntegralReductivity : SGA3StandardGL2Reductivity p hp)
    (targetIntegralReductivity :
      AffineGroupHopf.IsReductive
        (standardTargetIntegralGroup p hp coverIntegralReductivity)) :
    (standardTargetIntegralModel p hp coverIntegralReductivity
        targetIntegralReductivity).rationalIntegralLevel.map
        (AffineGroupHopf.Hom.pointsMap (A := ℚ)
          ModularCurveToricTarget.toCover) ≤
      (standardCoverIntegralModel p hp
        coverIntegralReductivity).rationalIntegralLevel :=
  IntegralModelAtP.map_rationalIntegralLevel_le
    (standardTargetIntegralModel p hp coverIntegralReductivity
      targetIntegralReductivity)
    (standardCoverIntegralModel p hp coverIntegralReductivity)
    (standardTargetIntegralToCover p hp coverIntegralReductivity)
    ModularCurveToricTarget.toCover
    (standardTargetIntegralToCover_genericFibre p hp coverIntegralReductivity
      targetIntegralReductivity)

/-- The fixed target hyperspecial level maps into the standard adjoint level;
this is derived from the actual integral composite. -/
theorem standardTargetToAdjointLevelCompatibility
    (p : ℕ) (hp : p.Prime)
    (coverIntegralReductivity : SGA3StandardGL2Reductivity p hp)
    (adjointIntegralReductivity :
      SGA3StandardPGL2IntegralReductivity p hp)
    (targetIntegralReductivity :
      AffineGroupHopf.IsReductive
        (standardTargetIntegralGroup p hp coverIntegralReductivity)) :
    (standardTargetIntegralModel p hp coverIntegralReductivity
        targetIntegralReductivity).rationalIntegralLevel.map
        (AffineGroupHopf.Hom.pointsMap (A := ℚ)
          ModularCurveToricTarget.toAdjoint) ≤
      (standardAdjointIntegralModel p hp
        adjointIntegralReductivity).rationalIntegralLevel :=
  IntegralModelAtP.map_rationalIntegralLevel_le
    (standardTargetIntegralModel p hp coverIntegralReductivity
      targetIntegralReductivity)
    (standardAdjointIntegralModel p hp adjointIntegralReductivity)
    (standardTargetIntegralToAdjoint p hp coverIntegralReductivity
      adjointIntegralReductivity)
    ModularCurveToricTarget.toAdjoint
    (standardTargetIntegralToAdjoint_genericFibre p hp
      coverIntegralReductivity adjointIntegralReductivity
      targetIntegralReductivity)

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

/-- The literal reductive-closure predicate on the modular rank-two context.
The represented generic group and its integral closure are both the standard
`GL₂`; the remaining mathematical assertion is exactly reductivity of that
actual `GL₂/ℤ_(p)` model. -/
def StandardModularReductiveClosureAtP
    {G : Type} [Group G] {p : ℕ} {hp : p.Prime}
    (ctx : GoodLatticeSourceContext p hp G) : Prop :=
  HEq ctx (ModularCurveGoodLattice.context p hp) ∧
    SGA3StandardGL2Reductivity p hp

/-- The literal good-embedding predicate on the same fixed modular context.
In rank two the standard symplectic similitude group is `GL₂`, so Va3's
numerical bound and reductivity of the represented integral model are the
complete specialized criterion. -/
def StandardModularGoodEmbeddingAtP
    {G : Type} [Group G] {p : ℕ} {hp : p.Prime}
    (ctx : SymplecticEmbeddingContext p hp G) : Prop :=
  HEq ctx (ModularCurveGoodLattice.embedding p hp) ∧
    5 ≤ p ∧ SGA3StandardGL2Reductivity p hp

/-- The internally fixed good-embedding semantics for the modular candidate.
Callers no longer choose the meaning of either Vasiu goodness predicate. -/
def standardModularEmbeddingBoundary : GoodEmbeddingBoundary.{0} where
  IsReductiveZariskiClosureWithRespectTo := StandardModularReductiveClosureAtP
  IsGoodEmbeddingWithRespectTo := StandardModularGoodEmbeddingAtP

/-- Reductivity of the actual standard integral `GL₂` proves the literal
modular closure predicate. -/
theorem standardModular_reductiveZariskiClosure
    {p : ℕ} {hp : p.Prime}
    (hred : SGA3StandardGL2Reductivity p hp) :
    standardModularEmbeddingBoundary.IsReductiveZariskiClosureWithRespectTo
      (ModularCurveGoodLattice.context p hp) := by
  exact ⟨HEq.rfl, hred⟩

/-- The prime bound and standard integral reductivity prove the literal
rank-two modular good-embedding predicate. -/
theorem standardModular_goodEmbedding
    {p : ℕ} {hp : p.Prime} (five_le_p : 5 ≤ p)
    (hred : SGA3StandardGL2Reductivity p hp) :
    standardModularEmbeddingBoundary.IsGoodEmbeddingWithRespectTo
      (ModularCurveGoodLattice.embedding p hp) := by
  exact ⟨HEq.rfl, five_le_p, hred⟩

/-- **Va3, Theorem 6.5.1.1(b) (universal derived-isogeny clause).**
For every abelian-type realization of the fixed modular adjoint datum, the
derived group of Vasiu's constructed Hodge cover admits an isogeny to the
derived group of that realization.

This is the exact proposition-valued classical source input at the already
constructed objects.  It asserts existence, rather than asking the caller to
choose the isogeny family consumed by `CorrectedGoodHodgeCoverSourceData`.
Citation: Vasiu, *Integral canonical models of Shimura varieties of
preabelian type*, arXiv:math/0307098, Theorem 6.5.1.1(b). -/
def VasiuTheorem6511b : Prop :=
  ∀ A : AbelianTypeRealization boundary (.adjoint),
    ∃ phi : AffineGroupHopf.Hom
        ModularCurveDerived.specialLinear.toAffineGroup A.derived.toAffineGroup,
      AffineGroupHopf.Hom.IsCentralIsogeny phi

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
semantics fixed internally.  The Weil-restriction realization is the canonical
identity restriction `Res_{ℚ/ℚ}(PGL₂) ≃ PGL₂`.  The universal derived isogenies
are selected internally from the exact proposition-valued source theorem
`VasiuTheorem6511b`; the good-embedding semantics are the fixed literal
rank-two predicates above.  Callers do not choose that family, the cover or
adjoint data, their groups, their Shimura predicates, their integral models,
the quotient map, its centre, reflex compatibility, or either goodness
predicate. -/
noncomputable def correctedGoodHodgeCoverSourceData
    {p : ℕ} {hp : p.Prime}
    (five_le_p : 5 ≤ p)
    (T : GL2Adjoint.StandardAdjointQuotientFppfTheorem)
    (theorem6511b : VasiuTheorem6511b) :
    CorrectedGoodHodgeCoverSourceData p hp boundary
      standardModularEmbeddingBoundary where
  five_le_p := five_le_p
  adjointGroup := ModularCurveShimura.adjointGroup
  totallyRealField := TotallyRealUnramifiedField.rat hp
  simpleAdjointGroupOverF := ModularCurveShimura.adjointGroup
  isWeilRestriction :=
    IsWeilRestrictionOf.identity ModularCurveShimura.adjointGroup
  coverGroup := ModularCurveShimura.rationalGroup
  coverDatum := .cover
  adjointIsShimuraPair := adjoint_isShimuraPair T
  adjointIsAdjointAbelianType := adjoint_isAdjointAbelianType T
  coverIsShimuraPair := cover_isShimuraPair
  coverIsHodgeType := cover_isHodgeType
  coverToAdjoint := GL2Adjoint.adjointQuotient
  coverToAdjoint_mapsDatum := quotient_mapsDatum
  coverCentre := GL2Adjoint.centre
  coverCentre_isCentral := GL2Adjoint.centre_isCentral
  coverToAdjoint_isCentralQuotient := GL2Adjoint.adjointCentralQuotient T
  coverDerived := ModularCurveDerived.specialLinear
  derivedIsogeny := fun A =>
    ⟨Classical.choose (theorem6511b A), Classical.choose_spec (theorem6511b A)⟩
  reflexFieldCompatibility := by
    rw [reflexField_eq_rat, reflexField_eq_rat]
    exact (ReflexNumberField.composite_idem ReflexNumberField.rat).symm
  goodLatticeContext := ModularCurveGoodLattice.context p hp
  goodLatticeAtP :=
    ⟨ModularCurveGoodLattice.lattice_inducesPerfectForm p hp,
      standardModular_reductiveZariskiClosure
        (standardGL2IntegralReductivity p hp)⟩
  goodEmbeddingAtP :=
    standardModular_goodEmbedding five_le_p
      (standardGL2IntegralReductivity p hp)
  coverIntegralModel :=
    standardCoverIntegralModel p hp (standardGL2IntegralReductivity p hp)
  adjointIntegralModel :=
    standardAdjointIntegralModel p hp (standardPGL2IntegralReductivity p hp)
  adjointIntegralModel_genericFibreReductive :=
    standardAdjointIntegralModel_genericFibreReductive p hp
      (standardPGL2IntegralReductivity p hp)
  coverPAdicLevel := fixedCoverPAdicLevel p hp
  adjointPAdicLevel := standardModularAdjointPAdicLevel p hp
  pAdicLevelCompatibility :=
    standardModularCoverPAdicLevel_mapsTo_adjoint p hp
  coverAwayFromPLevel := standardModularCoverAwayFromPLevel p hp
  adjointAwayFromPLevel := standardModularAdjointAwayFromPLevel p hp
  awayFromPLevelCompatibility :=
    standardModularCoverAwayFromPLevel_mapsTo_adjoint p hp
  coverFiniteAdelicLevel := standardModularCoverFiniteAdelicLevel
  adjointFiniteAdelicLevel := standardModularAdjointFiniteAdelicLevel
  finiteAdelicLevelCompatibility :=
    standardModularCoverFiniteAdelicLevel_mapsTo_adjoint

/-! ## Direct modular preabelian-transfer supplier -/

open CategoryTheory

/-- Construct the preabelian transfer carrier for the distinct modular toric
target while fixing every presently constructed semantic field internally.

The standard `SL₂ → PGL₂` central isogeny is consumed here through its exact
SGA 3 source theorem; callers do not state the later target-ordered conclusion.
The remaining explicit inputs are precisely the still-open R1D/GST
canonical-model package.  Rational, adjoint-integral and target-integral
reductivity are no longer caller inputs.  The three integral models and all
three level containments are constructed internally. -/
noncomputable def correctedPreabelianTransferData
    {p : ℕ} {hp : p.Prime}
    (B : ModelGeometryBoundary boundary)
    (five_le_p : 5 ≤ p)
    (T : GL2Adjoint.StandardAdjointQuotientFppfTheorem)
    (theorem6511b : VasiuTheorem6511b)
    (standardDerivedCentralIsogeny :
      ModularCurveToricTarget.SGA3StandardSL2AdjointCentralIsogeny)
    (baseModel : IntegralModelScheme (basePrime p hp).localRing)
    (baseModel_isICM : B.IsIntegralCanonicalModel
      ModularCurveShimura.adjointGroup
      standardModularAdjointFiniteAdelicLevel
      (.adjoint) (boundary.reflexField (.adjoint)) (basePrime p hp) baseModel)
    (baseTower : FiniteLevelTower (basePrime p hp).localRing baseModel)
    (coverModel : IntegralModelScheme (basePrime p hp).localRing)
    (coverGenericToBaseModel : GenericToModelMap
      (B.genericShimuraVariety ModularCurveShimura.rationalGroup
        standardModularCoverFiniteAdelicLevel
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
      standardModularCoverFiniteAdelicLevel
      (.cover) (boundary.reflexField (.adjoint)) (basePrime p hp) coverModel) :
    CorrectedPreabelianTransferData p hp boundary
      standardModularEmbeddingBoundary B where
  hodgeCover := correctedGoodHodgeCoverSourceData five_le_p T theorem6511b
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
    standardTargetIntegralModel p hp (standardGL2IntegralReductivity p hp)
      (standardTargetIntegralReductivity p hp)
  targetPAdicLevel := fixedTargetPAdicLevel p hp
  targetAwayFromPLevel := toricTargetAwayFromPLevel p hp
  targetFiniteAdelicLevel := toricTargetFiniteAdelicLevel
  targetToBasePAdicLevelCompatibility := by
    simpa [ModularCurveToricTarget.toAdjoint] using
      PAdicLevel.mapsTo_comp (fixedTargetPAdicLevel p hp)
        (fixedCoverPAdicLevel p hp)
        (standardModularAdjointPAdicLevel p hp)
        ModularCurveToricTarget.toCover
        GL2Adjoint.adjointQuotient
        (fixedTargetPAdicLevel_mapsTo_cover p hp)
        (standardModularCoverPAdicLevel_mapsTo_adjoint p hp)
  targetToBaseAwayFromPLevelCompatibility := by
    simpa [ModularCurveToricTarget.toAdjoint] using
      AwayFromPLevel.mapsTo_comp (toricTargetAwayFromPLevel p hp)
        (standardModularCoverAwayFromPLevel p hp)
        (standardModularAdjointAwayFromPLevel p hp)
        ModularCurveToricTarget.toCover
        GL2Adjoint.adjointQuotient
        (toricTargetAwayFromPLevel_mapsTo_cover p hp)
        (standardModularCoverAwayFromPLevel_mapsTo_adjoint p hp)
  targetToBaseFiniteAdelicLevelCompatibility := by
    simpa [ModularCurveToricTarget.toAdjoint] using
      FiniteAdelicLevel.mapsTo_comp toricTargetFiniteAdelicLevel
        standardModularCoverFiniteAdelicLevel
        standardModularAdjointFiniteAdelicLevel
        ModularCurveToricTarget.toCover GL2Adjoint.adjointQuotient
        toricTargetFiniteAdelicLevel_mapsTo_cover
        standardModularCoverFiniteAdelicLevel_mapsTo_adjoint
  targetToCover := ModularCurveToricTarget.toCover
  targetToCover_mapsDatum := targetToCover_mapsDatum
  targetToCover_coverDerivedEmbedding_commutes :=
    ModularCurveToricTarget.toCover_comp_coverDerivedEmbedding
  targetToCoverPAdicLevelCompatibility :=
    fixedTargetPAdicLevel_mapsTo_cover p hp
  targetToCoverAwayFromPLevelCompatibility :=
    toricTargetAwayFromPLevel_mapsTo_cover p hp
  targetToCoverFiniteAdelicLevelCompatibility :=
    toricTargetFiniteAdelicLevel_mapsTo_cover
  toricReflexField_le_adjoint := by
    rw [reflexField_eq_rat]
    change ReflexNumberField.rat.field ≤ ReflexNumberField.rat.field
    exact le_rfl
  baseReflexField_le := le_rfl
  basePrime := basePrime p hp
  baseModel := baseModel
  baseModel_isICM := baseModel_isICM
  baseTower := baseTower
  coverModel := coverModel
  coverGenericToBaseModel := coverGenericToBaseModel
  coverNormalization := coverNormalization
  coverNormalization_over := coverNormalization_over
  coverNormalization_isNormalization := coverNormalization_isNormalization
  coverModel_proEtale := coverModel_proEtale
  coverModel_isICM := coverModel_isICM

end ModularCurveLiteralSemantics
end VasiuICM
