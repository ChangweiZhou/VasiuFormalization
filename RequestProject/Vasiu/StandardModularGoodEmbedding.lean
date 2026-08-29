import RequestProject.Vasiu.StandardModularReductivity
import RequestProject.Conditional.CorrectedHodgeCoverSourceData

/-!
# The represented reductive closure in the modular good-lattice boundary

This module connects the exact represented closure theorem to Vasiu's
good-lattice semantics without identifying an arbitrary context by a tag.  A
represented closure model contains the rational represented source, its
integral similitude ambient, the actual generic embedding, and a point-level
comparison with the embedding stored in the good-lattice context.  Its
schematic closure is then constructed by extension-contraction.

For the standard modular context all these objects are the ones constructed in
`StandardModularZariskiClosure`; complete split type-`A1` reductivity of that
closure is the theorem from `StandardModularReductivity`.
-/

namespace VasiuICM

open StandardModularZariskiClosure
open SourceFaithfulSplitRankOne

namespace GoodLatticeSourceContext

/-- A represented realization of the Zariski-closure construction attached to
an actual good-lattice context.  The generic embedding must agree on rational
points with the embedding stored in the context. -/
structure RepresentedClosureModel {p : ℕ} {hp : p.Prime}
    {G : Type} [Group G] (ctx : GoodLatticeSourceContext p hp G) where
  source : AffineGroupHopf ℚ
  sourcePointsEquiv : source.Points ℚ ≃* G
  ambient : AffineGroupHopf (IntLocalizedAt p hp)
  genericEmbedding : AffineGroupHopf.Hom source (ambient.genericFibre ℚ)
  genericEmbedding_isIsomorphism : genericEmbedding.IsIsomorphism
  ambientGenericPointsEquiv :
    (ambient.genericFibre ℚ).Points ℚ ≃* similitudeGroup ctx.psi
  embedding_compatibility : ∀ g : source.Points ℚ,
    ambientGenericPointsEquiv
        (AffineGroupHopf.Hom.pointsMap genericEmbedding g) =
      ctx.embedding.f (sourcePointsEquiv g)

namespace RepresentedClosureModel

variable {p : ℕ} {hp : p.Prime} {G : Type} [Group G]
variable {ctx : GoodLatticeSourceContext p hp G}

/-- The scheme-theoretic image ideal of the represented generic embedding. -/
noncomputable def genericImageIdeal (C : RepresentedClosureModel ctx) :
    HopfIdeal ℚ (C.ambient.genericFibre ℚ).Coord :=
  HopfIdeal.kerOfSurjective C.genericEmbedding
    C.genericEmbedding_isIsomorphism.2

/-- The extension-contraction input determined by a represented closure
model. -/
noncomputable def input (C : RepresentedClosureModel ctx) :
    GenericFibreSubgroupData where
  R := IntLocalizedAt p hp
  K := ℚ
  ambient := C.ambient
  genericIdeal := C.genericImageIdeal

/-- The actual flat schematic closure over `ℤ_(p)`, constructed using that
`ℤ_(p)` is Dedekind. -/
noncomputable def closureData (C : RepresentedClosureModel ctx) :
    FlatClosureGroupData C.input := by
  letI : IsDedekindDomain C.input.R := by
    change IsDedekindDomain (IntLocalizedAt p hp)
    infer_instance
  exact C.input.flatClosureGroupDataOfDedekind

end RepresentedClosureModel

/-- The represented, source-faithful meaning of reductive Zariski closure for
the split modular type-`A1` route.  This quantifies over an actual realization
of the context embedding and applies the complete root-datum group-scheme
predicate to its extension-contraction closure. -/
def HasReductiveRepresentedClosureOfTypeA1 {p : ℕ} {hp : p.Prime}
    {G : Type} [Group G] (ctx : GoodLatticeSourceContext p hp G) : Prop :=
  ∃ C : RepresentedClosureModel ctx,
    IsReductiveGroupSchemeOfTypeA1 C.closureData.closureGroup

end GoodLatticeSourceContext

namespace StandardModularGoodEmbedding

/-- The rational points of the generic fibre of the integral rank-two
similitude ambient are the similitudes in the modular context. -/
noncomputable def ambientGenericPointsEquiv (p : ℕ) (hp : p.Prime) :
    ((StandardModularZariskiClosure.integralSimilitudeGroup p hp).genericFibre ℚ).Points ℚ ≃*
      similitudeGroup (ModularCurveGoodLattice.context p hp).psi :=
  (GeneralLinearCoordinate.affineGroupBaseChangePointsMulEquiv
      (Fin 2) (IntLocalizedAt p hp) ℚ ℚ).trans
    (MulEquiv.ofBijective
      (StandardModularZariskiClosure.pointsToSimilitudes ℚ ℚ)
      (StandardModularZariskiClosure.pointsToSimilitudes_bijective ℚ ℚ))

/-- The exact represented closure model attached to the standard modular
good-lattice context. -/
noncomputable def representedClosureModel (p : ℕ) (hp : p.Prime) :
    GoodLatticeSourceContext.RepresentedClosureModel
      (ModularCurveGoodLattice.context p hp) where
  source := ModularCurveShimura.rationalGroup
  sourcePointsEquiv := MulEquiv.refl _
  ambient := StandardModularZariskiClosure.integralSimilitudeGroup p hp
  genericEmbedding := StandardModularZariskiClosure.genericEmbedding p hp
  genericEmbedding_isIsomorphism :=
    StandardModularZariskiClosure.genericEmbedding_isIsomorphism p hp
  ambientGenericPointsEquiv := ambientGenericPointsEquiv p hp
  embedding_compatibility := by
    intro g
    exact DFunLike.congr_fun
      (StandardModularReductivity.representedGenericEmbedding_eq_context p hp) g

/-- The closure model above reconstructs the same extension-contraction input
used by `StandardModularZariskiClosure`. -/
theorem representedClosureModel_input_eq (p : ℕ) (hp : p.Prime) :
    (representedClosureModel p hp).input =
      StandardModularZariskiClosure.input p hp := by
  rfl

/-- The standard modular context has the actual represented reductive closure
of split type `A1`. -/
theorem hasReductiveRepresentedClosureOfTypeA1 (p : ℕ) (hp : p.Prime) :
    (ModularCurveGoodLattice.context p hp).HasReductiveRepresentedClosureOfTypeA1 := by
  refine ⟨representedClosureModel p hp, ?_⟩
  change IsReductiveGroupSchemeOfTypeA1
    (StandardModularZariskiClosure.closureData p hp).closureGroup
  exact StandardModularReductivity.exactClosure_isReductiveGroupSchemeOfTypeA1 p hp

/-- Give the reductive-closure clause its represented mathematical meaning
while retaining the still-open source good-embedding predicate.  The latter
arbitrary boundary is removed only at Gate 3D. -/
def sourceFaithfulBoundary (E : GoodEmbeddingBoundary.{0}) :
    GoodEmbeddingBoundary.{0} where
  IsReductiveZariskiClosureWithRespectTo := fun ctx =>
    ctx.HasReductiveRepresentedClosureOfTypeA1
  IsGoodEmbeddingWithRespectTo := E.IsGoodEmbeddingWithRespectTo

/-- Reductivity of the exact modular closure is now proved at the represented
boundary, rather than supplied by a modular constructor caller. -/
theorem reductiveZariskiClosureAtP (p : ℕ) (hp : p.Prime)
    (E : GoodEmbeddingBoundary.{0}) :
    (sourceFaithfulBoundary E).IsReductiveZariskiClosureWithRespectTo
      (ModularCurveGoodLattice.context p hp) :=
  hasReductiveRepresentedClosureOfTypeA1 p hp

end StandardModularGoodEmbedding
end VasiuICM
