import RequestProject.Vasiu.StandardModularReductivity
import RequestProject.Vasiu.StandardModularClosureGeometricReductivity
import RequestProject.Conditional.CorrectedHodgeCoverSourceData

/-!
# The represented modular closure in the good-lattice boundary

This module connects the exact represented closure theorem to Vasiu's
good-lattice semantics without identifying an arbitrary context by a tag.  A
represented closure model contains the rational represented source, its
integral similitude ambient, the actual generic embedding, and a point-level
comparison with the embedding stored in the good-lattice context.  Its
schematic closure is then constructed by extension-contraction.

For the standard modular context all these objects are the ones constructed in
`StandardModularZariskiClosure`; the complete split type-`A1` presentation of
that closure is the theorem from `StandardModularReductivity`.  This module
does not identify that presentation with genuine reductivity.
-/

namespace VasiuICM

open StandardModularZariskiClosure
open SourceFaithfulSplitRankOne
open StandardModularGL2GeometricReductivity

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

/-- Honest reductive geometric fibres for a represented rank-two closure.
The coordinate equivalence supplies the faithful representation in which the
unipotent radical is tested. -/
noncomputable def HasReductiveGL2GeometricFibres
    (C : RepresentedClosureModel ctx) : Prop :=
  ∀ (K : Type) [Field K] [Algebra (IntLocalizedAt p hp) K] [IsAlgClosed K],
    letI : Algebra C.input.R K := by
      change Algebra (IntLocalizedAt p hp) K
      infer_instance
    let H := C.closureData.closureGroup.baseChange K
    ∃ e : H.Coord ≃ₐc[K]
        (StandardModularGL2GeometricReductivity.StandardGL2 K).Coord,
      H.IsSmooth ∧ H.IsConnected ∧
        ∀ U : H.ClosedSubgroup,
          U.toAffineGroup.IsSmooth →
          U.toAffineGroup.IsConnected →
          IsFunctoriallyNormal U →
          StandardModularClosureGeometricReductivity.IsNaturallyUnipotentVia e U →
          U = AffineGroupHopf.ClosedSubgroup.trivialSubgroup H

end RepresentedClosureModel

/-- The represented closure attached to the context has the complete split
type-`A1` presentation.  This quantifies over an actual realization of the
context embedding and applies the explicit presentation predicate to its
extension-contraction closure. -/
def HasCompleteSplitA1RepresentedClosure {p : ℕ} {hp : p.Prime}
    {G : Type} [Group G] (ctx : GoodLatticeSourceContext p hp G) : Prop :=
  ∃ C : RepresentedClosureModel ctx,
    HasCompleteSplitA1Presentation C.closureData.closureGroup

/-- The context has an actual represented rank-two closure with honest
reductive geometric fibres. -/
noncomputable def HasReductiveGL2RepresentedClosure
    {p : ℕ} {hp : p.Prime} {G : Type} [Group G]
    (ctx : GoodLatticeSourceContext p hp G) : Prop :=
  ∃ C : RepresentedClosureModel ctx, C.HasReductiveGL2GeometricFibres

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

/-- The represented closure of the standard modular context has the complete
split type-`A1` presentation. -/
theorem hasCompleteSplitA1RepresentedClosure (p : ℕ) (hp : p.Prime) :
    (ModularCurveGoodLattice.context p hp).HasCompleteSplitA1RepresentedClosure := by
  refine ⟨representedClosureModel p hp, ?_⟩
  change HasCompleteSplitA1Presentation
    (StandardModularZariskiClosure.closureData p hp).closureGroup
  exact StandardModularReductivity.exactClosure_hasCompleteSplitA1Presentation p hp

/-- Fixed source semantics for the rank-two modular route.  Reductivity means
that an actual represented closure has smooth connected geometric fibres and
trivial smooth connected normal unipotent radical.  Goodness of the embedding
means that the represented source is the full rank-two similitude group on
rational points, as is the case for `GL₂ = GSp₂`. -/
noncomputable def rankTwoBoundary : GoodEmbeddingBoundary.{0} where
  IsReductiveZariskiClosureWithRespectTo := fun ctx =>
    GoodLatticeSourceContext.HasReductiveGL2RepresentedClosure ctx
  IsGoodEmbeddingWithRespectTo := fun embedding =>
    Function.Bijective embedding.f

/-- Gate 3B supplies the reductivity clause of the fixed modular boundary at
the exact represented schematic closure. -/
theorem exactClosure_isReductiveWithRespectTo
    (p : ℕ) (hp : p.Prime) :
    rankTwoBoundary.IsReductiveZariskiClosureWithRespectTo
      (ModularCurveGoodLattice.context p hp) := by
  refine ⟨representedClosureModel p hp, ?_⟩
  dsimp [GoodLatticeSourceContext.RepresentedClosureModel.HasReductiveGL2GeometricFibres]
  intro K _ _ _
  letI : Algebra (StandardModularZariskiClosure.input p hp).R K := by
    change Algebra (IntLocalizedAt p hp) K
    infer_instance
  refine ⟨StandardModularZariskiClosure.closureFibreEquiv p hp K, ?_⟩
  exact StandardModularClosureGeometricReductivity.exactClosure_hasReductiveGeometricFibres
    p hp K

/-- The actual modular embedding is the full rank-two similitude embedding. -/
theorem embedding_isGoodWithRespectTo
    (p : ℕ) (hp : p.Prime) :
    rankTwoBoundary.IsGoodEmbeddingWithRespectTo
      (ModularCurveGoodLattice.context p hp).embedding :=
  StandardModularZariskiClosure.context_embedding_bijective p hp

end StandardModularGoodEmbedding
end VasiuICM
