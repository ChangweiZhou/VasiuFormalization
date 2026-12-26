import RequestProject.Conditional.CorrectedPreabelianTransferBase
import RequestProject.Vasiu.StandardModularReflexPrimeBase
import RequestProject.Vasiu.ModularCurveAdjointDatum
import RequestProject.Vasiu.ModularCurveShimuraDatum
import RequestProject.Vasiu.ModularCurveDerivedGroup
import RequestProject.Vasiu.StandardModularGroupModels
import RequestProject.Vasiu.ModularCurveToricTargetHodgeCompatibility
import RequestProject.Vasiu.ModularCurveSL2FaithfullyFlat
import RequestProject.Vasiu.StandardModularAdjointPrimeToPLevel

/-! Exact literal modular Shimura semantics, separated from integral models,
Target-M residual wrappers, and all old integral-canonical-model consumers.
All declarations retain their original names and bodies. -/
namespace VasiuICM.ModularCurveLiteralSemantics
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
an actual morphism commuting with the actual Deligne morphisms (Va3 2.4). The directions
`adjoint → cover` and `adjoint → target` are stated like the others; that they are empty is a
theorem (`ModularCurveAdjointMapsNonexistence.not_mapsDatum_adjoint_cover`, `..._target`). The
direction `cover → target` (`g ↦ (g, 1)`) is genuine and is stated like the others.  The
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
  | .adjoint, .cover => Nonempty (HodgeMapRealization f
      (datumRealGroup .adjoint) (datumRealGroup .cover)
      (datumHodge .adjoint) (datumHodge .cover))
  | .adjoint, .adjoint => Nonempty (HodgeMapRealization f
      (datumRealGroup .adjoint) (datumRealGroup .adjoint)
      (datumHodge .adjoint) (datumHodge .adjoint))
  -- `GL₂ → GL₂ × Gₘ, g ↦ (g, 1)` is a Hodge-compatible map: this direction is genuine.
  | .cover, .target => Nonempty (HodgeMapRealization f
      (datumRealGroup .cover) (datumRealGroup .target)
      (datumHodge .cover) (datumHodge .target))
  | .adjoint, .target => Nonempty (HodgeMapRealization f
      (datumRealGroup .adjoint) (datumRealGroup .target)
      (datumHodge .adjoint) (datumHodge .target))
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

theorem reflexField_eq_rat (X : Datum) :
    boundary.reflexField X = ReflexNumberField.rat :=
  ModularCurveShimura.adjointReflexField_eq_rat


#print axioms boundary
#print axioms quotient_mapsDatum
#print axioms standardDerivedCentralIsogeny
end VasiuICM.ModularCurveLiteralSemantics
