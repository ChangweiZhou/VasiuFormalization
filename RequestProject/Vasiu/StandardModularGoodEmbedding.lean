import RequestProject.Vasiu.StandardModularReductivity
import RequestProject.Vasiu.StandardModularClosureGeometricReductivity
import RequestProject.Vasiu.Va3RankTwoGoodEmbedding
import RequestProject.Conditional.CorrectedHodgeCoverSourceData
import Mathlib.LinearAlgebra.TensorProduct.Basis

set_option backward.isDefEq.respectTransparency false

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

/-- An isomorphic represented generic embedding has no scheme-theoretic image
equations.  This is independent of coordinates and of the chosen good-lattice
context. -/
theorem genericImageIdeal_eq_bot (C : RepresentedClosureModel ctx) :
    C.genericImageIdeal = ⊥ := by
  apply HopfIdeal.ext
  rw [genericImageIdeal, HopfIdeal.kerOfSurjective_toIdeal]
  exact (RingHom.injective_iff_ker_eq_bot _).mp
    C.genericEmbedding_isIsomorphism.1

/-- The extension-contraction input determined by a represented closure
model. -/
noncomputable def input (C : RepresentedClosureModel ctx) :
    GenericFibreSubgroupData where
  R := IntLocalizedAt p hp
  K := ℚ
  ambient := C.ambient
  genericIdeal := C.genericImageIdeal

/-- If the integral ambient coordinate ring injects into its generic fibre,
extension–contraction of the represented generic image ideal is still zero. -/
theorem contractedIdeal_eq_bot (C : RepresentedClosureModel ctx)
    (hGeneric : Function.Injective C.input.toGeneric) :
    C.input.contractedIdeal = ⊥ := by
  change Ideal.comap (RingHomClass.toRingHom C.input.toGeneric) C.genericImageIdeal.toIdeal = ⊥
  rw [genericImageIdeal_eq_bot C]
  change RingHom.ker (C.input.toGeneric :
    C.input.ambient.Coord →+* C.input.genericGroup.Coord) = ⊥
  rw [← RingHom.injective_iff_ker_eq_bot]
  exact hGeneric

/-- The actual flat schematic closure over `ℤ_(p)`, constructed using that
`ℤ_(p)` is Dedekind. -/
noncomputable def closureData (C : RepresentedClosureModel ctx) :
    FlatClosureGroupData C.input := by
  letI : IsDedekindDomain C.input.R := by
    change IsDedekindDomain (IntLocalizedAt p hp)
    infer_instance
  exact C.input.flatClosureGroupDataOfDedekind

/-- The Hopf ideal cutting out the represented flat closure is zero. -/
theorem closureHopfIdeal_eq_bot (C : RepresentedClosureModel ctx)
    (hGeneric : Function.Injective C.input.toGeneric) :
    C.closureData.toContractedClosureData.toHopfIdeal = ⊥ := by
  apply HopfIdeal.ext
  exact contractedIdeal_eq_bot C hGeneric

/-- Under the generic-fibre injection, the represented schematic closure is
the whole integral ambient group. -/
theorem closureClosedSubgroup_eq_whole (C : RepresentedClosureModel ctx)
    (hGeneric : Function.Injective C.input.toGeneric) :
    C.closureData.toContractedClosureData.toClosedSubgroup =
      AffineGroupHopf.ClosedSubgroup.whole C.ambient := by
  apply AffineGroupHopf.ClosedSubgroup.ext
  exact closureHopfIdeal_eq_bot C hGeneric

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

/-- The identity mixed tensor is fixed by conjugation after arbitrary
commutative base change.  This is the integral stabilizer input underlying the
rank-two tensor family, not merely its rational-fibre invariance. -/
theorem rankTwoIntegralIdentityTensor_conjugation_invariant
    (R : Type) [CommRing R]
    (g : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R)) :
    g.toLinearMap.comp (LinearMap.id.comp g.symm.toLinearMap) =
      LinearMap.id := by
  ext x
  simp

/-- Over every localized-base algebra, coordinate automorphisms are exactly
the points of the ambient group in the represented closure model. -/
noncomputable def baseChangedLinearAutomorphismsEquivRepresentedAmbientPoints
    (p : ℕ) (hp : p.Prime)
    (A : Type) [CommRing A] [Algebra (IntLocalizedAt p hp) A] :
    ((Fin 2 → A) ≃ₗ[A] (Fin 2 → A)) ≃*
      (representedClosureModel p hp).ambient.Points A :=
  (StandardModularZariskiClosure.pointsLinearEquiv
    (IntLocalizedAt p hp) A).symm

/-- The singleton identity-tensor family after arbitrary localized base
change. -/
def rankTwoSection51BaseChangedTensorFamily
    (p : ℕ) (hp : p.Prime)
    (A : Type) [CommRing A] [Algebra (IntLocalizedAt p hp) A] :
    Fin 1 → Module.End A (Fin 2 → A) :=
  fun _ ↦ LinearMap.id

/-- The coordinate stabilizer of the base-changed identity-tensor family. -/
def rankTwoSection51BaseChangedTensorStabilizer
    (p : ℕ) (hp : p.Prime)
    (A : Type) [CommRing A] [Algebra (IntLocalizedAt p hp) A] :
    Set ((Fin 2 → A) ≃ₗ[A] (Fin 2 → A)) :=
  {g | ∀ i : Fin 1,
    g.toLinearMap.comp
        ((rankTwoSection51BaseChangedTensorFamily p hp A i).comp
          g.symm.toLinearMap) =
      rankTwoSection51BaseChangedTensorFamily p hp A i}

/-- The identity mixed tensor imposes no equation after any commutative
localized base change: its coordinate stabilizer is the full linear group. -/
theorem rankTwoSection51BaseChangedTensorStabilizer_eq_fullLinearGroup
    (p : ℕ) (hp : p.Prime)
    (A : Type) [CommRing A] [Algebra (IntLocalizedAt p hp) A] :
    rankTwoSection51BaseChangedTensorStabilizer p hp A = Set.univ := by
  ext g
  simp only [rankTwoSection51BaseChangedTensorStabilizer, Set.mem_setOf_eq,
    Set.mem_univ, iff_true]
  intro i
  change g.toLinearMap.comp (LinearMap.id.comp g.symm.toLinearMap) = LinearMap.id
  exact rankTwoIntegralIdentityTensor_conjugation_invariant A g

/-- The coordinate stabilizer is an actual subgroup of the base-changed
linear automorphism group.  Its carrier is the tensor-fixing locus, rather
than an independently chosen copy of the full group. -/
def rankTwoSection51BaseChangedTensorStabilizerSubgroup
    (p : ℕ) (hp : p.Prime)
    (A : Type) [CommRing A] [Algebra (IntLocalizedAt p hp) A] :
    Subgroup ((Fin 2 → A) ≃ₗ[A] (Fin 2 → A)) where
  carrier := rankTwoSection51BaseChangedTensorStabilizer p hp A
  mul_mem' := by
    rw [rankTwoSection51BaseChangedTensorStabilizer_eq_fullLinearGroup]
    simp
  one_mem' := by
    rw [rankTwoSection51BaseChangedTensorStabilizer_eq_fullLinearGroup]
    simp
  inv_mem' := by
    rw [rankTwoSection51BaseChangedTensorStabilizer_eq_fullLinearGroup]
    simp

/-- At every localized-base algebra, the represented ambient points are
exactly the stabilizer of the base-changed identity mixed tensor. -/
theorem baseChangedIdentityTensorStabilizer_image_eq_representedAmbientPoints
    (p : ℕ) (hp : p.Prime)
    (A : Type) [CommRing A] [Algebra (IntLocalizedAt p hp) A] :
    baseChangedLinearAutomorphismsEquivRepresentedAmbientPoints p hp A ''
        rankTwoSection51BaseChangedTensorStabilizer p hp A = Set.univ := by
  rw [rankTwoSection51BaseChangedTensorStabilizer_eq_fullLinearGroup]
  exact Set.image_univ_of_surjective
    (baseChangedLinearAutomorphismsEquivRepresentedAmbientPoints p hp A).surjective

/-- The represented subgroup cut out by the base-changed identity tensor.
Its carrier is identified below with the image of the coordinate stabilizer,
so the definition records the exact represented object rather than merely a
pointwise predicate. -/
noncomputable def representedIdentityTensorStabilizer
    (p : ℕ) (hp : p.Prime)
    (A : Type) [CommRing A] [Algebra (IntLocalizedAt p hp) A] :
    Subgroup ((representedClosureModel p hp).ambient.Points A) :=
  Subgroup.map
    (baseChangedLinearAutomorphismsEquivRepresentedAmbientPoints p hp A).toMonoidHom
    (rankTwoSection51BaseChangedTensorStabilizerSubgroup p hp A)

/-- The represented identity-tensor stabilizer has exactly the carrier
obtained from the coordinate stabilizer under the represented `GL₂` point
equivalence. -/
theorem representedIdentityTensorStabilizer_carrier_eq_image
    (p : ℕ) (hp : p.Prime)
    (A : Type) [CommRing A] [Algebra (IntLocalizedAt p hp) A] :
    (↑(representedIdentityTensorStabilizer p hp A) :
        Set ((representedClosureModel p hp).ambient.Points A)) =
      baseChangedLinearAutomorphismsEquivRepresentedAmbientPoints p hp A ''
        rankTwoSection51BaseChangedTensorStabilizer p hp A := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- Algebra maps preserve the represented identity-tensor stabilizer.  The
statement is inclusion rather than equality because an arbitrary algebra map
need not be surjective on represented points. -/
theorem representedIdentityTensorStabilizer_natural
    (p : ℕ) (hp : p.Prime)
    (A B : Type) [CommRing A] [CommRing B]
    [Algebra (IntLocalizedAt p hp) A] [Algebra (IntLocalizedAt p hp) B]
    (f : A →ₐ[IntLocalizedAt p hp] B) :
    Subgroup.map
        (AffineGroupHopf.Points.mapAlg (representedClosureModel p hp).ambient f)
        (representedIdentityTensorStabilizer p hp A) ≤
      representedIdentityTensorStabilizer p hp B := by
  have target_eq_top : representedIdentityTensorStabilizer p hp B = ⊤ := by
    ext y
    change y ∈ (↑(representedIdentityTensorStabilizer p hp B) :
      Set ((representedClosureModel p hp).ambient.Points B)) ↔ True
    rw [representedIdentityTensorStabilizer_carrier_eq_image,
      baseChangedIdentityTensorStabilizer_image_eq_representedAmbientPoints]
    simp
  rw [target_eq_top]
  exact le_top

/-- The identity mixed tensor on an arbitrary module over a commutative ring.
This is the coordinate-free family needed for the universal quantifiers in
Va3 (4.3.5), where the enveloping lattice is not fixed in advance. -/
def rankTwoSection51FreeModuleTensorFamily
    (R : Type) [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M] :
    Fin 1 → Module.End R M :=
  fun _ ↦ LinearMap.id

/-- The automorphisms of an arbitrary module fixing its identity mixed
tensor. -/
def rankTwoSection51FreeModuleTensorStabilizer
    (R : Type) [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M] :
    Set (M ≃ₗ[R] M) :=
  {g | ∀ i : Fin 1,
    g.toLinearMap.comp
        ((rankTwoSection51FreeModuleTensorFamily R M i).comp g.symm.toLinearMap) =
      rankTwoSection51FreeModuleTensorFamily R M i}

/-- At every faithfully flat integral base allowed in Va3 (4.3.5), the
identity mixed tensor on every free module has the full linear automorphism
group as its stabilizer.  This removes the fixed-coordinate restriction from
the tensor-stabilizer input; identifying the schematic closure and proving it
reductive remain separate steps. -/
theorem rankTwoSection51FreeModuleTensorStabilizer_eq_fullLinearGroup
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M] :
    rankTwoSection51FreeModuleTensorStabilizer R M = Set.univ := by
  ext g
  simp only [rankTwoSection51FreeModuleTensorStabilizer, Set.mem_setOf_eq,
    Set.mem_univ, iff_true]
  intro i
  change g.toLinearMap.comp (LinearMap.id.comp g.symm.toLinearMap) = LinearMap.id
  ext x
  simp

/-- The coordinate calculation behind the rank-two identity
`GSp₂ = GL₂`: every two-by-two linear transformation scales the standard
alternating form by its determinant.  This is the algebraic input needed to
identify the generic similitude group attached to an arbitrary rank-two
enveloping lattice before taking its schematic closure in Va3 (4.3.5). -/
theorem rankTwoAlternatingForm_matrix_similitude
    (R : Type) [CommRing R]
    (a b c d x₀ x₁ y₀ y₁ : R) :
    (a * x₀ + b * x₁) * (c * y₀ + d * y₁) -
        (c * x₀ + d * x₁) * (a * y₀ + b * y₁) =
      (a * d - b * c) * (x₀ * y₁ - x₁ * y₀) := by
  ring

/-- In any chosen basis of a free rank-two module, an endomorphism scales the
coordinate alternating form by the determinant of its two basis columns.
This transports `rankTwoAlternatingForm_matrix_similitude` from the fixed
coordinate lattice to an arbitrary rank-two enveloping lattice, which is the
next universal input in Va3 (4.3.5). -/
theorem rankTwoAlternatingForm_basis_similitude
    (R : Type) [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M) (g : M →ₗ[R] M) (x y : M) :
    let a := e.repr (g (e 0)) 0
    let b := e.repr (g (e 1)) 0
    let c := e.repr (g (e 0)) 1
    let d := e.repr (g (e 1)) 1
    e.repr (g x) 0 * e.repr (g y) 1 -
        e.repr (g x) 1 * e.repr (g y) 0 =
      (a * d - b * c) *
        (e.repr x 0 * e.repr y 1 - e.repr x 1 * e.repr y 0) := by
  dsimp only
  have coord (z : M) (i : Fin 2) :
      e.repr (g z) i =
        e.repr z 0 * e.repr (g (e 0)) i +
          e.repr z 1 * e.repr (g (e 1)) i := by
    conv_lhs => rw [← e.sum_repr z]
    rw [Fin.sum_univ_two]
    simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
      smul_eq_mul]
  rw [coord x 0, coord x 1, coord y 0, coord y 1]
  ring

/-- The arbitrary based rank-two similitude identity is preserved by every
commutative-ring homomorphism, with its determinant multiplier transported by
the same map.  This is the coefficient-level naturality input for promoting
the objectwise arbitrary-lattice `GL₂ = GSp₂` equivalences to a represented
group equivalence. -/
theorem rankTwoAlternatingForm_basis_similitude_map
    (R : Type) [CommRing R]
    (S : Type) [CommRing S]
    (f : R →+* S)
    (M : Type) [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M) (g : M →ₗ[R] M) (x y : M) :
    f (e.repr (g x) 0 * e.repr (g y) 1 -
        e.repr (g x) 1 * e.repr (g y) 0) =
      f (e.repr (g (e 0)) 0 * e.repr (g (e 1)) 1 -
          e.repr (g (e 1)) 0 * e.repr (g (e 0)) 1) *
        f (e.repr x 0 * e.repr y 1 - e.repr x 1 * e.repr y 0) := by
  simpa only [map_mul] using! congrArg f
    (rankTwoAlternatingForm_basis_similitude R M e g x y)

/-- The coordinate matrix of an endomorphism of a based rank-two module.
This is the matrix whose scalar extension represents the endomorphism on the
base-changed coordinate plane. -/
noncomputable def rankTwoBasisMatrix
    (R : Type) [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M) (g : M →ₗ[R] M) :
    Matrix (Fin 2) (Fin 2) R :=
  fun i j ↦ e.repr (g (e j)) i

/-- Scalar extension of the coordinate matrix of a based rank-two
endomorphism satisfies the similitude identity on *all* vectors over the
target ring.  In particular, this upgrades coefficient naturality on vectors
coming from the source module to the functor-of-points identity required for
the represented rank-two similitude model. -/
theorem rankTwoBasisMatrix_map_similitude
    (R : Type) [CommRing R]
    (S : Type) [CommRing S]
    (f : R →+* S)
    (M : Type) [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M) (g : M →ₗ[R] M)
    (x y : Fin 2 → S) :
    standardSymplecticOn S
        (Matrix.mulVec ((rankTwoBasisMatrix R M e g).map f) x)
        (Matrix.mulVec ((rankTwoBasisMatrix R M e g).map f) y) =
      f (e.repr (g (e 0)) 0 * e.repr (g (e 1)) 1 -
          e.repr (g (e 1)) 0 * e.repr (g (e 0)) 1) *
        standardSymplecticOn S x y := by
  change
    Matrix.mulVec ((rankTwoBasisMatrix R M e g).map f) x 0 *
          Matrix.mulVec ((rankTwoBasisMatrix R M e g).map f) y 1 -
        Matrix.mulVec ((rankTwoBasisMatrix R M e g).map f) x 1 *
          Matrix.mulVec ((rankTwoBasisMatrix R M e g).map f) y 0 =
      f (e.repr (g (e 0)) 0 * e.repr (g (e 1)) 1 -
          e.repr (g (e 1)) 0 * e.repr (g (e 0)) 1) *
        (x 0 * y 1 - x 1 * y 0)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    rankTwoBasisMatrix, Matrix.map_apply, map_sub, map_mul]
  ring

/-- The multiplier in the basis-transported rank-two similitude identity is
a unit whenever the linear transformation is an automorphism.  Thus every
rank-two linear automorphism supplies a genuine similitude multiplier over an
arbitrary commutative base ring, not merely a scalar satisfying the form
identity. -/
theorem rankTwoAlternatingForm_basis_multiplier_isUnit
    (R : Type) [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M) (g : M ≃ₗ[R] M) :
    IsUnit
      (e.repr (g (e 0)) 0 * e.repr (g (e 1)) 1 -
        e.repr (g (e 1)) 0 * e.repr (g (e 0)) 1) := by
  have hdet : IsUnit (LinearMap.det (g : M →ₗ[R] M)) :=
    LinearEquiv.isUnit_det' g
  convert hdet using 1
  rw [← LinearMap.det_toMatrix e, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, LinearEquiv.coe_coe]

/-- The arbitrary-basis coordinate matrix of a rank-two linear automorphism
has unit determinant.  This is the exact invertibility input needed to package
that matrix as a `GL₂` point, prior to proving its scalar-extension naturality
as a represented-group point. -/
theorem rankTwoBasisMatrix_det_isUnit
    (R : Type) [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M) (g : M ≃ₗ[R] M) :
    IsUnit (rankTwoBasisMatrix R M e g).det := by
  rw [Matrix.det_fin_two]
  simpa only [rankTwoBasisMatrix, LinearEquiv.coe_coe] using!
    rankTwoAlternatingForm_basis_multiplier_isUnit R M e g

/-- The coordinate matrix of an arbitrary based rank-two automorphism remains
an actual `GL₂` point after every commutative-ring base change.  This is the
typed point needed to compare arbitrary-lattice stabilizers with the
represented standard rank-two group functorially. -/
noncomputable def rankTwoBasisMatrixMappedGL2Point
    (R : Type) [CommRing R]
    (S : Type) [CommRing S]
    (f : R →+* S)
    (M : Type) [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M) (g : M ≃ₗ[R] M) :
    Matrix.GeneralLinearGroup (Fin 2) S := by
  have hdet : IsUnit ((rankTwoBasisMatrix R M e g).map f).det := by
    simpa only [Matrix.det_fin_two, Matrix.map_apply, map_sub, map_mul] using!
      (rankTwoBasisMatrix_det_isUnit R M e g).map f
  exact Matrix.GeneralLinearGroup.mk''
    ((rankTwoBasisMatrix R M e g).map f) hdet

@[simp] theorem rankTwoBasisMatrixMappedGL2Point_coe
    (R : Type) [CommRing R]
    (S : Type) [CommRing S]
    (f : R →+* S)
    (M : Type) [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M) (g : M ≃ₗ[R] M) :
    (rankTwoBasisMatrixMappedGL2Point R S f M e g :
      Matrix (Fin 2) (Fin 2) S) =
        (rankTwoBasisMatrix R M e g).map f :=
  by simp [rankTwoBasisMatrixMappedGL2Point]

/-- The represented `GL₂` point attached to an arbitrary based rank-two
automorphism commutes with every localized algebra map.  Thus the mapped
matrix from `rankTwoBasisMatrixMappedGL2Point` is the actual image under the
represented functor of points, not only an entrywise-compatible matrix. -/
theorem rankTwoBasisMatrixMappedGL2Point_pointsMapAlg
    (p : ℕ) (hp : p.Prime)
    (R S : Type) [CommRing R] [CommRing S]
    [Algebra (IntLocalizedAt p hp) R]
    [Algebra (IntLocalizedAt p hp) S]
    (f : R →ₐ[IntLocalizedAt p hp] S)
    (M : Type) [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M) (g : M ≃ₗ[R] M) :
    AffineGroupHopf.Points.mapAlg
        (representedClosureModel p hp).ambient f
        ((StandardModularZariskiClosure.pointsLinearEquiv
          (IntLocalizedAt p hp) R).symm
          ((Matrix.GeneralLinearGroup.toLin
            (rankTwoBasisMatrixMappedGL2Point R R (RingHom.id R) M e g)).toLinearEquiv)) =
      (StandardModularZariskiClosure.pointsLinearEquiv
        (IntLocalizedAt p hp) S).symm
        ((Matrix.GeneralLinearGroup.toLin
          (rankTwoBasisMatrixMappedGL2Point R S f.toRingHom M e g)).toLinearEquiv) := by
  apply GeneralLinearCoordinate.algHom_ext_entry
    (Fin 2) (IntLocalizedAt p hp)
  intro i j
  change f
      (((StandardModularZariskiClosure.pointsLinearEquiv
        (IntLocalizedAt p hp) R).symm
        ((Matrix.GeneralLinearGroup.toLin
          (rankTwoBasisMatrixMappedGL2Point R R (RingHom.id R) M e g)).toLinearEquiv))
        (GeneralLinearCoordinate.entry (Fin 2) (IntLocalizedAt p hp) i j)) =
      ((StandardModularZariskiClosure.pointsLinearEquiv
      (IntLocalizedAt p hp) S).symm
      ((Matrix.GeneralLinearGroup.toLin
        (rankTwoBasisMatrixMappedGL2Point R S f.toRingHom M e g)).toLinearEquiv))
      (GeneralLinearCoordinate.entry (Fin 2) (IntLocalizedAt p hp) i j)
  simp [StandardModularZariskiClosure.pointsLinearEquiv,
    GeneralLinearCoordinate.affineGroupPointsMulEquiv,
    GeneralLinearCoordinate.affineGroupPointsEquiv,
    GeneralLinearCoordinate.pointsEquiv]
  let zR : Matrix.GeneralLinearGroup (Fin 2) R :=
    Matrix.GeneralLinearGroup.toLin.symm
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv R (Fin 2 → R)).symm
        ((Matrix.GeneralLinearGroup.toLin
          (rankTwoBasisMatrixMappedGL2Point R R (RingHom.id R) M e g)).toLinearEquiv))
  let zS : Matrix.GeneralLinearGroup (Fin 2) S :=
    Matrix.GeneralLinearGroup.toLin.symm
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv S (Fin 2 → S)).symm
        ((Matrix.GeneralLinearGroup.toLin
          (rankTwoBasisMatrixMappedGL2Point R S f.toRingHom M e g)).toLinearEquiv))
  change f (GeneralLinearCoordinate.pointOfMatrix
      (Fin 2) (IntLocalizedAt p hp) zR
      (GeneralLinearCoordinate.entry (Fin 2) (IntLocalizedAt p hp) i j)) =
    GeneralLinearCoordinate.pointOfMatrix
      (Fin 2) (IntLocalizedAt p hp) zS
      (GeneralLinearCoordinate.entry (Fin 2) (IntLocalizedAt p hp) i j)
  rw [GeneralLinearCoordinate.pointOfMatrix_entry
      (Fin 2) (IntLocalizedAt p hp) zR i j,
    GeneralLinearCoordinate.pointOfMatrix_entry
      (Fin 2) (IntLocalizedAt p hp) zS i j]
  dsimp only [zR, zS]
  have hR :
      (LinearMap.GeneralLinearGroup.generalLinearEquiv R (Fin 2 → R)).symm
          ((Matrix.GeneralLinearGroup.toLin
            (rankTwoBasisMatrixMappedGL2Point R R (RingHom.id R) M e g)).toLinearEquiv) =
        Matrix.GeneralLinearGroup.toLin
          (rankTwoBasisMatrixMappedGL2Point R R (RingHom.id R) M e g) := by
    apply (LinearMap.GeneralLinearGroup.generalLinearEquiv R (Fin 2 → R)).symm_apply_eq.mpr
    rfl
  have hS :
      (LinearMap.GeneralLinearGroup.generalLinearEquiv S (Fin 2 → S)).symm
          ((Matrix.GeneralLinearGroup.toLin
            (rankTwoBasisMatrixMappedGL2Point R S f.toRingHom M e g)).toLinearEquiv) =
        Matrix.GeneralLinearGroup.toLin
          (rankTwoBasisMatrixMappedGL2Point R S f.toRingHom M e g) := by
    apply (LinearMap.GeneralLinearGroup.generalLinearEquiv S (Fin 2 → S)).symm_apply_eq.mpr
    rfl
  rw [hR, hS,
    Matrix.GeneralLinearGroup.toLin.symm_apply_apply,
    Matrix.GeneralLinearGroup.toLin.symm_apply_apply]
  simp [rankTwoBasisMatrixMappedGL2Point_coe]

/-- The alternating form on a free rank-two module transported from its
chosen basis coordinates. -/
noncomputable def rankTwoAlternatingFormInBasis
    (R : Type) [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M) : LinearMap.BilinForm R M :=
  LinearMap.mk₂ R
    (fun x y =>
      e.repr x 0 * e.repr y 1 - e.repr x 1 * e.repr y 0)
    (by
      intro x x' y
      simp only [map_add, Finsupp.add_apply]
      ring)
    (by
      intro c x y
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
      ring)
    (by
      intro x y y'
      simp only [map_add, Finsupp.add_apply]
      ring)
    (by
      intro c x y
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]
      ring)

@[simp] theorem rankTwoAlternatingFormInBasis_apply
    (R : Type) [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M) (x y : M) :
    rankTwoAlternatingFormInBasis R M e x y =
      e.repr x 0 * e.repr y 1 - e.repr x 1 * e.repr y 0 :=
  rfl

/-- Every automorphism of a based free rank-two module is a similitude of
the transported alternating form. -/
noncomputable def rankTwoLinearAutomorphismsToSimilitudes
    (R : Type) [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M) :
    (M ≃ₗ[R] M) →* similitudeGroup (rankTwoAlternatingFormInBasis R M e) where
  toFun g := by
    refine ⟨g, ?_⟩
    rcases rankTwoAlternatingForm_basis_multiplier_isUnit R M e g with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    intro x y
    simpa [hc] using! rankTwoAlternatingForm_basis_similitude R M e g x y
  map_one' := by
    apply Subtype.ext
    rfl
  map_mul' g h := by
    apply Subtype.ext
    rfl

/-- The rank-two identity `GL(M) = GSp(M, ψ)` as an actual group
equivalence for every based free rank-two module.  This is stronger than the
pointwise alternating-form calculation: it identifies the full integral
automorphism group with the genuine similitude group, uniformly over the
commutative base ring. -/
noncomputable def rankTwoLinearAutomorphismsMulEquivSimilitudes
    (R : Type) [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M) :
    (M ≃ₗ[R] M) ≃* similitudeGroup (rankTwoAlternatingFormInBasis R M e) where
  toFun := rankTwoLinearAutomorphismsToSimilitudes R M e
  invFun := fun g ↦ g.1
  left_inv := fun _ ↦ rfl
  right_inv := by
    intro g
    apply Subtype.ext
    rfl
  map_mul' := (rankTwoLinearAutomorphismsToSimilitudes R M e).map_mul

/-- For every based free rank-two module, its full linear automorphism group
is exactly the genuine similitude group of the transported alternating form.
This is the universal integral `GL₂ = GSp₂` identification needed before
taking the Va3 (4.3.5) schematic closure. -/
noncomputable def rankTwoLinearAutomorphismsEquivSimilitudes
    (R : Type) [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M) :
    (M ≃ₗ[R] M) ≃* similitudeGroup (rankTwoAlternatingFormInBasis R M e) :=
  MulEquiv.ofBijective (rankTwoLinearAutomorphismsToSimilitudes R M e) <| by
    constructor
    · intro g h hgh
      exact Subtype.ext_iff.mp hgh
    · intro g
      exact ⟨g.1, Subtype.ext rfl⟩

/-- On every faithfully flat integral rank-two enveloping lattice, the exact
stabilizer of the identity mixed tensor maps onto the genuine symplectic
similitude group.  Thus the arbitrary-lattice stabilizer occurring in Va3
(4.3.5) is identified with `GSp₂`, rather than only with an abstract copy of
the full linear automorphism group. -/
theorem rankTwoSection51FreeModuleTensorStabilizer_image_eq_similitudes
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M) :
    rankTwoLinearAutomorphismsMulEquivSimilitudes R M e ''
        rankTwoSection51FreeModuleTensorStabilizer R M = Set.univ := by
  rw [rankTwoSection51FreeModuleTensorStabilizer_eq_fullLinearGroup p hp R M]
  exact Set.image_univ_of_surjective
    (rankTwoLinearAutomorphismsMulEquivSimilitudes R M e).surjective

/-- Every rank-two similitude point has a unique preimage in the identity-tensor
stabilizer of an arbitrary faithfully flat integral free lattice.  This is the
objectwise bijectivity input for lifting the stabilizer identification from a
set-theoretic image statement to a natural represented-group equivalence. -/
theorem rankTwoSection51FreeModuleTensorStabilizer_existsUnique_preimage
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M) :
    ∀ s, ∃! g : M ≃ₗ[R] M,
      g ∈ rankTwoSection51FreeModuleTensorStabilizer R M ∧
        rankTwoLinearAutomorphismsMulEquivSimilitudes R M e g = s := by
  intro s
  let E := rankTwoLinearAutomorphismsMulEquivSimilitudes R M e
  refine ⟨E.symm s, ?_, ?_⟩
  · constructor
    · rw [rankTwoSection51FreeModuleTensorStabilizer_eq_fullLinearGroup p hp R M]
      exact Set.mem_univ _
    · exact E.apply_symm_apply s
  · intro g hg
    apply E.injective
    rw [hg.2, E.apply_symm_apply]

/-- The identity tensor on the standard localized rank-two lattice, written
in the integral coordinates supplied by `ModularCurveGoodLattice.latticeCoordinates`. -/
def rankTwoSection51LocalizedTensorFamily (p : ℕ) (hp : p.Prime) :
    Fin 1 → Module.End (IntLocalizedAt p hp) (Fin 2 → IntLocalizedAt p hp) :=
  fun _ ↦ LinearMap.id

/-- The exact stabilizer of the singleton identity-tensor family on the
localized standard lattice coordinates. -/
def rankTwoSection51LocalizedTensorStabilizer (p : ℕ) (hp : p.Prime) :
    Set ((Fin 2 → IntLocalizedAt p hp) ≃ₗ[IntLocalizedAt p hp]
      (Fin 2 → IntLocalizedAt p hp)) :=
  {g | ∀ i : Fin 1,
    g.toLinearMap.comp
        ((rankTwoSection51LocalizedTensorFamily p hp i).comp g.symm.toLinearMap) =
      rankTwoSection51LocalizedTensorFamily p hp i}

/-- The identity tensor imposes no proper equation on the localized
rank-two linear group: its integral stabilizer is the full group. -/
theorem rankTwoSection51LocalizedTensorStabilizer_eq_fullLinearGroup
    (p : ℕ) (hp : p.Prime) :
    rankTwoSection51LocalizedTensorStabilizer p hp = Set.univ := by
  ext g
  simp only [rankTwoSection51LocalizedTensorStabilizer, Set.mem_setOf_eq,
    Set.mem_univ, iff_true]
  intro i
  change g.toLinearMap.comp (LinearMap.id.comp g.symm.toLinearMap) = LinearMap.id
  exact rankTwoIntegralIdentityTensor_conjugation_invariant
    (IntLocalizedAt p hp) g

/-- In the standard lattice coordinates, linear automorphisms are exactly the
integral points of the represented rank-two similitude ambient.  This is the
integral `GSp₂ = GL₂` comparison, at the dependent localized base ring. -/
noncomputable def localizedLinearAutomorphismsEquivIntegralSimilitudePoints
    (p : ℕ) (hp : p.Prime) :
    ((Fin 2 → IntLocalizedAt p hp) ≃ₗ[IntLocalizedAt p hp]
      (Fin 2 → IntLocalizedAt p hp)) ≃*
      (StandardModularZariskiClosure.integralSimilitudeGroup p hp).Points
        (IntLocalizedAt p hp) :=
  (StandardModularZariskiClosure.pointsLinearEquiv
    (IntLocalizedAt p hp) (IntLocalizedAt p hp)).symm

/-- Under the exact coordinate equivalence, the stabilized identity-tensor
group is all integral points of the represented similitude closure. -/
theorem localizedIdentityTensorStabilizer_image_eq_integralSimilitudePoints
    (p : ℕ) (hp : p.Prime) :
    localizedLinearAutomorphismsEquivIntegralSimilitudePoints p hp ''
        rankTwoSection51LocalizedTensorStabilizer p hp = Set.univ := by
  rw [rankTwoSection51LocalizedTensorStabilizer_eq_fullLinearGroup]
  exact Set.image_univ_of_surjective
    (localizedLinearAutomorphismsEquivIntegralSimilitudePoints p hp).surjective

/-- The lattice-existence clause in Va3 §4.3.4 for the standard identity
tensor family.  In the coordinates supplied by the standard modular lattice,
the alternating form is perfect and the integral identity tensor becomes the
rational identity tensor after applying `ℤ_(p) → ℚ` coefficientwise.

This is the enveloping-lattice half of the source definition of "very well
positioned".  It deliberately does not assert the separate universal
reductive-closure condition of Va3 (4.3.5). -/
def RankTwoSection51StandardLatticeEnvelopsIdentityTensorFamily
    (p : ℕ) (hp : p.Prime) : Prop :=
  (ModularCurveGoodLattice.context p hp).InducesPerfectFormOnLattice ∧
    ∀ (i : Fin 1) (x : Fin 2 → IntLocalizedAt p hp) (j : Fin 2),
      algebraMap (IntLocalizedAt p hp) ℚ
          (rankTwoSection51LocalizedTensorFamily p hp i x j) =
        rankTwoSection51BaseChangedTensorFamily p hp ℚ i
          (fun k ↦ algebraMap (IntLocalizedAt p hp) ℚ (x k)) j

/-- The standard localized rank-two lattice envelops the identity mixed
tensor family in the exact sense above. -/
theorem rankTwoSection51StandardLattice_envelopsIdentityTensorFamily
    (p : ℕ) (hp : p.Prime) :
    RankTwoSection51StandardLatticeEnvelopsIdentityTensorFamily p hp := by
  refine ⟨ModularCurveGoodLattice.lattice_inducesPerfectForm p hp, ?_⟩
  intro i x j
  rfl

/-! ### The finite invariant mixed-tensor family for the rank-two representation -/

/-- The standard rank-two rational representation used by the identity mixed
tensor. -/
abbrev RankTwoSection51Space := Fin 2 → ℚ

/-- The singleton index for the standard identity mixed tensor. -/
abbrev RankTwoSection51TensorIndex := Fin 1

/-- The identity endomorphism, viewed as a `(1, 1)` mixed tensor. -/
def rankTwoSection51TensorFamily :
    RankTwoSection51TensorIndex → Module.End ℚ RankTwoSection51Space :=
  fun _ => LinearMap.id

/-- Every member of the standard singleton family has total tensor degree
two. -/
def rankTwoSection51TensorDegree : RankTwoSection51TensorIndex → ℕ :=
  fun _ => 2

theorem rankTwoSection51TensorDegree_le_two
    (i : RankTwoSection51TensorIndex) :
    rankTwoSection51TensorDegree i ≤ 2 := by
  rfl

/-- The identity mixed tensor is fixed by conjugation by every rational linear
automorphism of the rank-two representation. -/
theorem rankTwoSection51TensorFamily_conjugation_invariant
    (g : RankTwoSection51Space ≃ₗ[ℚ] RankTwoSection51Space)
    (i : RankTwoSection51TensorIndex) :
    g.toLinearMap.comp
        ((rankTwoSection51TensorFamily i).comp g.symm.toLinearMap) =
      rankTwoSection51TensorFamily i := by
  ext x
  simp [rankTwoSection51TensorFamily]

/-- Every member of the exact Section 5.1 family remains fixed by
conjugation after arbitrary commutative base change. -/
theorem rankTwoSection51BaseChangedTensorFamily_conjugation_invariant
    (p : ℕ) (hp : p.Prime)
    (A : Type) [CommRing A] [Algebra (IntLocalizedAt p hp) A]
    (g : (Fin 2 → A) ≃ₗ[A] (Fin 2 → A))
    (i : RankTwoSection51TensorIndex) :
    g.toLinearMap.comp
        ((rankTwoSection51BaseChangedTensorFamily p hp A i).comp
          g.symm.toLinearMap) =
      rankTwoSection51BaseChangedTensorFamily p hp A i := by
  ext x
  simp [rankTwoSection51BaseChangedTensorFamily]

/-- The identity-tensor stabilizer on a faithfully flat integral rank-two
lattice, as an actual subgroup of its linear automorphism group. -/
def rankTwoSection51FreeModuleTensorStabilizerSubgroup
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M] :
    Subgroup (M ≃ₗ[R] M) where
  carrier := rankTwoSection51FreeModuleTensorStabilizer R M
  one_mem' := by
    rw [rankTwoSection51FreeModuleTensorStabilizer_eq_fullLinearGroup p hp R M]
    exact Set.mem_univ _
  mul_mem' := by
    intro g h _ _
    rw [rankTwoSection51FreeModuleTensorStabilizer_eq_fullLinearGroup p hp R M]
    exact Set.mem_univ _
  inv_mem' := by
    intro g _
    rw [rankTwoSection51FreeModuleTensorStabilizer_eq_fullLinearGroup p hp R M]
    exact Set.mem_univ _

/-- On an arbitrary faithfully flat integral rank-two lattice, restriction of
the basis-dependent linear/similitude equivalence to the exact identity-tensor
stabilizer is a bijection onto the genuine similitude points.  This is the
pointwise equivalence needed before the stabilizer can be packaged as a
represented affine group. -/
theorem rankTwoSection51FreeModuleTensorStabilizer_bijective_similitudes
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M) :
    Function.Bijective (fun g :
        {g : M ≃ₗ[R] M |
          g ∈ rankTwoSection51FreeModuleTensorStabilizer R M} =>
      rankTwoLinearAutomorphismsMulEquivSimilitudes R M e g.1) := by
  constructor
  · intro g h hgh
    apply Subtype.ext
    exact (rankTwoLinearAutomorphismsMulEquivSimilitudes R M e).injective hgh
  · intro h
    have hh : h ∈ Set.univ := Set.mem_univ h
    rw [← rankTwoSection51FreeModuleTensorStabilizer_image_eq_similitudes
      p hp R M e] at hh
    rcases hh with ⟨g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, rfl⟩

/-- The arbitrary-lattice identity-tensor stabilizer is multiplicatively,
not merely set-theoretically, the genuine rank-two similitude group. -/
noncomputable def rankTwoSection51FreeModuleTensorStabilizerMulEquivSimilitudes
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M) :
    rankTwoSection51FreeModuleTensorStabilizerSubgroup p hp R M ≃*
      similitudeGroup (rankTwoAlternatingFormInBasis R M e) :=
  MulEquiv.ofBijective
    ((rankTwoLinearAutomorphismsMulEquivSimilitudes R M e).toMonoidHom.comp
      (rankTwoSection51FreeModuleTensorStabilizerSubgroup p hp R M).subtype)
    (by
      change Function.Bijective (fun g :
        {g : M ≃ₗ[R] M |
          g ∈ rankTwoSection51FreeModuleTensorStabilizer R M} =>
            rankTwoLinearAutomorphismsMulEquivSimilitudes R M e g.1)
      exact rankTwoSection51FreeModuleTensorStabilizer_bijective_similitudes
        p hp R M e)

/-- The arbitrary-lattice stabilizer equivalence does not change the underlying
linear automorphism.  This is the compatibility needed before its basis matrix
can be used as a represented affine-group point. -/
theorem rankTwoSection51FreeModuleTensorStabilizerMulEquivSimilitudes_coe
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M)
    (g : rankTwoSection51FreeModuleTensorStabilizerSubgroup p hp R M) :
    (((rankTwoSection51FreeModuleTensorStabilizerMulEquivSimilitudes
      p hp R M e) g : similitudeGroup
        (rankTwoAlternatingFormInBasis R M e)) : M ≃ₗ[R] M) = g.1 := by
  rfl

/-- The represented ambient point determined by an arbitrary based rank-two
tensor stabilizer element, after extension of its matrix coefficients. -/
noncomputable def rankTwoSection51FreeModuleTensorStabilizerRepresentedPoint
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (S : Type) [CommRing S] [Algebra (IntLocalizedAt p hp) S]
    (f : R →ₐ[IntLocalizedAt p hp] S)
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M)
    (g : rankTwoSection51FreeModuleTensorStabilizerSubgroup p hp R M) :
    (representedClosureModel p hp).ambient.Points S :=
  (StandardModularZariskiClosure.pointsLinearEquiv
      (IntLocalizedAt p hp) S).symm
    (Matrix.GeneralLinearGroup.toLin
      (rankTwoBasisMatrixMappedGL2Point R S f.toRingHom M e
        (((rankTwoSection51FreeModuleTensorStabilizerMulEquivSimilitudes
          p hp R M e) g : similitudeGroup
            (rankTwoAlternatingFormInBasis R M e)) : M ≃ₗ[R] M))).toLinearEquiv

/-- Extension of coefficients in the represented ambient group agrees with
extension of the basis matrix attached to the arbitrary-lattice stabilizer. -/
theorem rankTwoSection51FreeModuleTensorStabilizerRepresentedPoint_natural
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (S : Type) [CommRing S] [Algebra (IntLocalizedAt p hp) S]
    (f : R →ₐ[IntLocalizedAt p hp] S)
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M)
    (g : rankTwoSection51FreeModuleTensorStabilizerSubgroup p hp R M) :
    (AffineGroupHopf.Points.mapAlg (representedClosureModel p hp).ambient f)
        (rankTwoSection51FreeModuleTensorStabilizerRepresentedPoint
          p hp R R (AlgHom.id (IntLocalizedAt p hp) R) M e g) =
      rankTwoSection51FreeModuleTensorStabilizerRepresentedPoint
        p hp R S f M e g := by
  exact rankTwoBasisMatrixMappedGL2Point_pointsMapAlg p hp R S f M e _

/-- Conjugating through the chosen basis and then using the represented
rank-two ambient model packages the arbitrary-lattice tensor stabilizer as an
actual multiplicative map of represented points. -/
noncomputable def rankTwoSection51FreeModuleTensorStabilizerRepresentedHom
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M) :
    rankTwoSection51FreeModuleTensorStabilizerSubgroup p hp R M →*
      (representedClosureModel p hp).ambient.Points R where
  toFun := fun g =>
    baseChangedLinearAutomorphismsEquivRepresentedAmbientPoints p hp R
      (e.equivFun.symm.trans (g.1.trans e.equivFun))
  map_one' := by
    calc
      _ = baseChangedLinearAutomorphismsEquivRepresentedAmbientPoints p hp R 1 := by
        congr 1
        apply LinearEquiv.ext
        intro x
        exact e.equivFun.apply_symm_apply x
      _ = 1 := map_one _
  map_mul' := by
    intro g h
    calc
      _ = baseChangedLinearAutomorphismsEquivRepresentedAmbientPoints p hp R
          ((e.equivFun.symm.trans (g.1.trans e.equivFun)) *
            (e.equivFun.symm.trans (h.1.trans e.equivFun))) := by
        congr 1
        apply LinearEquiv.ext
        intro x
        change e.equivFun (g.1 (h.1 (e.equivFun.symm x))) =
          e.equivFun (g.1
            (e.equivFun.symm (e.equivFun (h.1 (e.equivFun.symm x)))))
        rw [e.equivFun.symm_apply_apply]
      _ = _ := map_mul _ _ _

/-- The represented multiplicative map remembers the original arbitrary
lattice automorphism faithfully. -/
theorem rankTwoSection51FreeModuleTensorStabilizerRepresentedHom_injective
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M) :
    Function.Injective
      (rankTwoSection51FreeModuleTensorStabilizerRepresentedHom p hp R M e) := by
  intro g h hgh
  have hcoord :=
    (baseChangedLinearAutomorphismsEquivRepresentedAmbientPoints p hp R).injective hgh
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  apply e.equivFun.injective
  have hx := LinearEquiv.congr_fun hcoord (e.equivFun x)
  simpa using! hx

/-- Every represented ambient point comes from the arbitrary-lattice
identity-tensor stabilizer: pull it back to a coordinate automorphism and
conjugate through the chosen basis. -/
theorem rankTwoSection51FreeModuleTensorStabilizerRepresentedHom_surjective
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M) :
    Function.Surjective
      (rankTwoSection51FreeModuleTensorStabilizerRepresentedHom p hp R M e) := by
  intro y
  let u : (Fin 2 → R) ≃ₗ[R] (Fin 2 → R) :=
    (baseChangedLinearAutomorphismsEquivRepresentedAmbientPoints p hp R).symm y
  let g : M ≃ₗ[R] M := e.equivFun.trans (u.trans e.equivFun.symm)
  have hg : g ∈ rankTwoSection51FreeModuleTensorStabilizer R M := by
    rw [rankTwoSection51FreeModuleTensorStabilizer_eq_fullLinearGroup p hp R M]
    exact Set.mem_univ g
  refine ⟨⟨g, hg⟩, ?_⟩
  change baseChangedLinearAutomorphismsEquivRepresentedAmbientPoints p hp R
      (e.equivFun.symm.trans (g.trans e.equivFun)) = y
  rw [← (baseChangedLinearAutomorphismsEquivRepresentedAmbientPoints
    p hp R).apply_symm_apply y]
  congr 1
  apply LinearEquiv.ext
  intro x
  change e.equivFun (g (e.equivFun.symm x)) = u x
  simp only [g, LinearEquiv.trans_apply]
  rw [e.equivFun.apply_symm_apply, e.equivFun.apply_symm_apply]

/-- Over every `ℤ_(p)`-algebra, the genuine base-changed identity-tensor
stabilizer is the represented rank-two ambient group.  This is the objectwise
represented equivalence used both by the Section 5.1 certificate and by the
natural all-points equivalence below. -/
noncomputable def
    rankTwoSection51BaseChangedTensorStabilizerRepresentedMulEquiv
    (p : ℕ) (hp : p.Prime)
    (S : Type) [CommRing S]
    [Algebra (IntLocalizedAt p hp) S] :
    rankTwoSection51BaseChangedTensorStabilizerSubgroup p hp S ≃*
      (representedClosureModel p hp).ambient.Points S :=
  let E := baseChangedLinearAutomorphismsEquivRepresentedAmbientPoints p hp S
  { toFun := fun g ↦ E g.1
    invFun := fun y ↦
      ⟨E.symm y, by
        change E.symm y ∈ rankTwoSection51BaseChangedTensorStabilizer p hp S
        rw [rankTwoSection51BaseChangedTensorStabilizer_eq_fullLinearGroup]
        exact Set.mem_univ _⟩
    left_inv := fun g ↦ by
      apply Subtype.ext
      exact E.symm_apply_apply g.1
    right_inv := E.apply_symm_apply
    map_mul' := fun g h ↦ E.map_mul g.1 h.1 }

/-- Conjugation by a chosen basis identifies the linear automorphism group of
an arbitrary free rank-two module with the coordinate linear automorphism
group.  This is the basis-transport step needed before the coordinate
stabilizer's represented-group equivalence can be used for an arbitrary
lattice. -/
noncomputable def rankTwoFreeModuleLinearAutomorphismsEquivCoordinate
    (R : Type) [CommRing R]
    (M : Type) [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M) :
    (M ≃ₗ[R] M) ≃* ((Fin 2 → R) ≃ₗ[R] (Fin 2 → R)) where
  toFun g := e.equivFun.symm.trans (g.trans e.equivFun)
  invFun g := e.equivFun.trans (g.trans e.equivFun.symm)
  left_inv g := by
    apply LinearEquiv.ext
    intro x
    change e.equivFun.symm
        (e.equivFun (g (e.equivFun.symm (e.equivFun x)))) = g x
    rw [e.equivFun.symm_apply_apply, e.equivFun.symm_apply_apply]
  right_inv g := by
    apply LinearEquiv.ext
    intro x
    change e.equivFun
        (e.equivFun.symm (g (e.equivFun (e.equivFun.symm x)))) = g x
    rw [e.equivFun.apply_symm_apply, e.equivFun.apply_symm_apply]
  map_mul' g h := by
    apply LinearEquiv.ext
    intro x
    change e.equivFun (g (h (e.equivFun.symm x))) =
      e.equivFun (g (e.equivFun.symm (e.equivFun (h (e.equivFun.symm x)))))
    rw [e.equivFun.symm_apply_apply]

/-- Basis transport identifies the identity-tensor stabilizer of every
faithfully flat integral free rank-two lattice with the coordinate
identity-tensor stabilizer.  Both stabilizers are the full linear
automorphism group, but this equivalence records the actual conjugation map
rather than merely comparing their carriers. -/
noncomputable def
    rankTwoSection51FreeModuleTensorStabilizerEquivCoordinate
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M) :
    rankTwoSection51FreeModuleTensorStabilizerSubgroup p hp R M ≃*
      rankTwoSection51BaseChangedTensorStabilizerSubgroup p hp R := by
  let f : rankTwoSection51FreeModuleTensorStabilizerSubgroup p hp R M →*
      rankTwoSection51BaseChangedTensorStabilizerSubgroup p hp R :=
    { toFun := fun g =>
        ⟨rankTwoFreeModuleLinearAutomorphismsEquivCoordinate R M e g.1, by
          change rankTwoFreeModuleLinearAutomorphismsEquivCoordinate R M e g.1 ∈
            rankTwoSection51BaseChangedTensorStabilizer p hp R
          rw [rankTwoSection51BaseChangedTensorStabilizer_eq_fullLinearGroup]
          exact Set.mem_univ _⟩
      map_one' := Subtype.ext
        (rankTwoFreeModuleLinearAutomorphismsEquivCoordinate R M e).map_one
      map_mul' := fun g h => Subtype.ext
        ((rankTwoFreeModuleLinearAutomorphismsEquivCoordinate R M e).map_mul g.1 h.1) }
  exact MulEquiv.ofBijective f <| by
    constructor
    · intro g h hgh
      apply Subtype.ext
      exact (rankTwoFreeModuleLinearAutomorphismsEquivCoordinate R M e).injective
        (congrArg Subtype.val hgh)
    · intro g
      let h := (rankTwoFreeModuleLinearAutomorphismsEquivCoordinate R M e).symm g.1
      have hh : h ∈ rankTwoSection51FreeModuleTensorStabilizer R M := by
        rw [rankTwoSection51FreeModuleTensorStabilizer_eq_fullLinearGroup p hp R M]
        exact Set.mem_univ _
      exact ⟨⟨h, hh⟩, Subtype.ext <|
        (rankTwoFreeModuleLinearAutomorphismsEquivCoordinate R M e).apply_symm_apply g.1⟩

/-- The arbitrary based rank-two identity-tensor stabilizer and the represented
ambient group are multiplicatively equivalent.  This packages the exact
injectivity and surjectivity of the represented conjugation map. -/
noncomputable def
    rankTwoSection51FreeModuleTensorStabilizerRepresentedMulEquiv
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M) :
    rankTwoSection51FreeModuleTensorStabilizerSubgroup p hp R M ≃*
      (representedClosureModel p hp).ambient.Points R :=
  (rankTwoSection51FreeModuleTensorStabilizerEquivCoordinate p hp R M e).trans
    (rankTwoSection51BaseChangedTensorStabilizerRepresentedMulEquiv p hp R)

/-- The actual scalar extension of an arbitrary free rank-two lattice.  This
is the module on which the all-`R`-algebra stabilizer functor must act; it is
kept distinct from the coordinate module until the chosen basis is extended. -/
abbrev rankTwoSection51BaseChangedFreeModule
    (R : Type) [CommRing R]
    (A : Type) [CommRing A] [Algebra R A]
    (M : Type) [AddCommGroup M] [Module R M] :=
  TensorProduct R A M

/-- A chosen rank-two basis extends to the genuine scalar-extended lattice. -/
noncomputable def rankTwoSection51BaseChangedFreeModuleBasis
    (R : Type) [CommRing R]
    (A : Type) [CommRing A] [Algebra R A]
    (M : Type) [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M) :
    Module.Basis (Fin 2) A (rankTwoSection51BaseChangedFreeModule R A M) :=
  e.baseChange A

@[simp] theorem rankTwoSection51BaseChangedFreeModuleBasis_apply
    (R : Type) [CommRing R]
    (A : Type) [CommRing A] [Algebra R A]
    (M : Type) [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M) (i : Fin 2) :
    rankTwoSection51BaseChangedFreeModuleBasis R A M e i = 1 ⊗ₜ[R] e i := by
  simp [rankTwoSection51BaseChangedFreeModuleBasis,
    rankTwoSection51BaseChangedFreeModule]

/-- Coordinates of a pure tensor in the extended basis are the original
lattice coordinates scaled by its new coefficient.  This is the exact
coordinate identity needed to transport the identity tensor and its
stabilizer over every `R`-algebra. -/
@[simp] theorem rankTwoSection51BaseChangedFreeModuleBasis_repr_tmul
    (R : Type) [CommRing R]
    (A : Type) [CommRing A] [Algebra R A]
    (M : Type) [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M) (a : A) (m : M) (i : Fin 2) :
    (rankTwoSection51BaseChangedFreeModuleBasis R A M e).repr (a ⊗ₜ[R] m) i =
      e.repr m i • a := by
  simp [rankTwoSection51BaseChangedFreeModuleBasis,
    rankTwoSection51BaseChangedFreeModule]

/-- The identity mixed tensor on the genuine scalar extension of an arbitrary
rank-two lattice has the full linear group as stabilizer.  This statement is
over the varying `R`-algebra itself and needs no domain or flatness hypothesis
on that test algebra. -/
theorem rankTwoSection51ArbitraryBasedLatticeTensorStabilizer_eq_univ
    (R : Type) [CommRing R]
    (A : Type) [CommRing A] [Algebra R A]
    (M : Type) [AddCommGroup M] [Module R M] :
    rankTwoSection51FreeModuleTensorStabilizer A
      (rankTwoSection51BaseChangedFreeModule R A M) = Set.univ := by
  ext g
  simp only [rankTwoSection51FreeModuleTensorStabilizer, Set.mem_setOf_eq,
    Set.mem_univ, iff_true]
  intro i
  change g.toLinearMap.comp (LinearMap.id.comp g.symm.toLinearMap) = LinearMap.id
  ext x
  simp

/-- The actual identity-tensor stabilizer subgroup on `A ⊗[R] M`.  Its
carrier is the tensor-fixing locus, rather than a coordinate copy chosen in
advance. -/
def rankTwoSection51ArbitraryBasedLatticeTensorStabilizerSubgroup
    (R : Type) [CommRing R]
    (A : Type) [CommRing A] [Algebra R A]
    (M : Type) [AddCommGroup M] [Module R M] :
    Subgroup
      ((rankTwoSection51BaseChangedFreeModule R A M) ≃ₗ[A]
        (rankTwoSection51BaseChangedFreeModule R A M)) where
  carrier := rankTwoSection51FreeModuleTensorStabilizer A
    (rankTwoSection51BaseChangedFreeModule R A M)
  one_mem' := by
    rw [rankTwoSection51ArbitraryBasedLatticeTensorStabilizer_eq_univ]
    exact Set.mem_univ _
  mul_mem' := by
    intro g h hg hh
    rw [rankTwoSection51ArbitraryBasedLatticeTensorStabilizer_eq_univ]
    exact Set.mem_univ _
  inv_mem' := by
    intro g hg
    rw [rankTwoSection51ArbitraryBasedLatticeTensorStabilizer_eq_univ]
    exact Set.mem_univ _

/-- The extended chosen basis identifies the genuine arbitrary-lattice
stabilizer over `A` with the coordinate identity-tensor stabilizer over the
same algebra. -/
noncomputable def
    rankTwoSection51ArbitraryBasedLatticeTensorStabilizerEquivCoordinate
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R]
    (A : Type) [CommRing A] [Algebra R A]
    [Algebra (IntLocalizedAt p hp) A]
    (M : Type) [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M) :
    rankTwoSection51ArbitraryBasedLatticeTensorStabilizerSubgroup R A M ≃*
      rankTwoSection51BaseChangedTensorStabilizerSubgroup p hp A := by
  let E := rankTwoFreeModuleLinearAutomorphismsEquivCoordinate A
    (rankTwoSection51BaseChangedFreeModule R A M)
    (rankTwoSection51BaseChangedFreeModuleBasis R A M e)
  refine
    { toFun := fun g ↦ ⟨E g.1, by
        change E g.1 ∈ rankTwoSection51BaseChangedTensorStabilizer p hp A
        rw [rankTwoSection51BaseChangedTensorStabilizer_eq_fullLinearGroup]
        exact Set.mem_univ _⟩
      invFun := fun y ↦ ⟨E.symm y.1, by
        change E.symm y.1 ∈ rankTwoSection51FreeModuleTensorStabilizer A
          (rankTwoSection51BaseChangedFreeModule R A M)
        rw [rankTwoSection51ArbitraryBasedLatticeTensorStabilizer_eq_univ]
        exact Set.mem_univ _⟩
      left_inv := fun g ↦ Subtype.ext (E.symm_apply_apply g.1)
      right_inv := fun y ↦ Subtype.ext (E.apply_symm_apply y.1)
      map_mul' := fun g h ↦ Subtype.ext (E.map_mul g.1 h.1) }

/-- The represented rank-two ambient group after scalar extension from
`ℤ_(p)` to an arbitrary coefficient ring.  This is the actual affine
group/Hopf object over `R`, with coordinate algebra
`R ⊗[ℤ_(p)] O(GSp₂)`, which the based-lattice stabilizer must represent. -/
noncomputable abbrev rankTwoSection51ScalarExtendedRepresentedAmbient
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [Algebra (IntLocalizedAt p hp) R] :
    AffineGroupHopf R :=
  (representedClosureModel p hp).ambient.baseChange R

/-- A fibre of the represented ambient after passage through an arbitrary
faithfully flat integral base is the same Hopf object as the direct fibre of
the genuine integral rank-two similitude model.  This cancels the intermediate
base ring at the coordinate Hopf-algebra level; it is the comparison needed
to transport the standard geometric-fibre reductivity theorem to an arbitrary
based lattice. -/
noncomputable def
    rankTwoSection51ScalarExtendedRepresentedAmbientFibreEquiv
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [Algebra (IntLocalizedAt p hp) R]
    (K : Type) [CommRing K] [Algebra R K]
    [Algebra (IntLocalizedAt p hp) K]
    [IsScalarTower (IntLocalizedAt p hp) R K] :
    ((rankTwoSection51ScalarExtendedRepresentedAmbient p hp R).baseChange K).Coord
        ≃ₐc[K]
      ((representedClosureModel p hp).ambient.baseChange K).Coord :=
  AffineGroupHopf.baseChangeTowerBialgEquiv R K
    (representedClosureModel p hp).ambient

/-- Every geometric fibre of the represented ambient obtained through an
arbitrary faithfully flat integral based lattice has the genuine `GL₂`
coordinate Hopf algebra.  This composes cancellation of the intermediate
base ring with the standard integral `GL₂` base-change equivalence, so the
dependent fibre itself -- rather than only the fixed standard model -- is
identified with the reductive rank-two model. -/
noncomputable def
    rankTwoSection51ScalarExtendedRepresentedAmbientFibreEquivGL2
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [Algebra (IntLocalizedAt p hp) R]
    (K : Type) [Field K] [Algebra R K]
    [Algebra (IntLocalizedAt p hp) K]
    [IsScalarTower (IntLocalizedAt p hp) R K] :
    ((rankTwoSection51ScalarExtendedRepresentedAmbient p hp R).baseChange K).Coord
        ≃ₐc[K]
      (GeneralLinearCoordinate.affineGroup (Fin 2) K).Coord :=
  (rankTwoSection51ScalarExtendedRepresentedAmbientFibreEquiv p hp R K).trans
    (GeneralLinearCoordinate.coordinateBaseChangeBialgEquiv
      (Fin 2) (IntLocalizedAt p hp) K)

/-- Every algebraically closed fibre of the represented ambient attached to
an arbitrary faithfully flat integral based lattice is honestly reductive in
the defining rank-two representation. -/
theorem
    rankTwoSection51ScalarExtendedRepresentedAmbient_hasReductiveGeometricFibres
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [Algebra (IntLocalizedAt p hp) R] :
    ∀ (K : Type) [Field K] [Algebra R K]
      [Algebra (IntLocalizedAt p hp) K]
      [IsScalarTower (IntLocalizedAt p hp) R K] [IsAlgClosed K],
      let H :=
        (rankTwoSection51ScalarExtendedRepresentedAmbient p hp R).baseChange K
      ∃ e : H.Coord ≃ₐc[K]
          (StandardModularGL2GeometricReductivity.StandardGL2 K).Coord,
        H.IsSmooth ∧ H.IsConnected ∧
          ∀ U : H.ClosedSubgroup,
            U.toAffineGroup.IsSmooth →
            U.toAffineGroup.IsConnected →
            IsFunctoriallyNormal U →
            StandardModularClosureGeometricReductivity.IsNaturallyUnipotentVia
              e U →
            U = AffineGroupHopf.ClosedSubgroup.trivialSubgroup H := by
  intro K _ _ _ _ _
  let H :=
    (rankTwoSection51ScalarExtendedRepresentedAmbient p hp R).baseChange K
  let e := rankTwoSection51ScalarExtendedRepresentedAmbientFibreEquivGL2
    p hp R K
  refine ⟨e, ?_, ?_, ?_⟩
  · letI : Algebra.Smooth K
        (StandardModularGL2GeometricReductivity.StandardGL2 K).Coord :=
      StandardModularGL2GeometricReductivity.standardGL2_isSmooth K
    exact Algebra.Smooth.of_equiv e.symm.toAlgEquiv
  · letI : ConnectedSpace
        (PrimeSpectrum
          (StandardModularGL2GeometricReductivity.StandardGL2 K).Coord) :=
      StandardModularGL2GeometricReductivity.standardGL2_isConnected K
    let hspec :
        PrimeSpectrum
            (StandardModularGL2GeometricReductivity.StandardGL2 K).Coord ≃ₜ
          PrimeSpectrum H.Coord :=
      PrimeSpectrum.homeomorphOfRingEquiv e.symm.toAlgEquiv.toRingEquiv
    exact hspec.surjective.connectedSpace hspec.continuous
  · intro U hsmooth _ hnormal hunipotent
    exact
      StandardModularClosureGeometricReductivity.smooth_normal_unipotent_closedSubgroup_eq_trivial_via
        e U hsmooth hnormal hunipotent

/-- Over every `R`-algebra, the coordinate realization of the base-changed
identity-tensor stabilizer is the functor of points of the actual scalar
extended affine group.  The second factor is the tensor-Hom adjunction for
the Hopf base change, so the target is represented over `R`, not merely the
old `ℤ_(p)`-group evaluated on one ring. -/
noncomputable def
    rankTwoSection51ScalarExtendedTensorStabilizerRepresentedMulEquiv
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [Algebra (IntLocalizedAt p hp) R]
    (A : Type) [CommRing A] [Algebra R A]
    [Algebra (IntLocalizedAt p hp) A]
    [IsScalarTower (IntLocalizedAt p hp) R A] :
    rankTwoSection51BaseChangedTensorStabilizerSubgroup p hp A ≃*
      (rankTwoSection51ScalarExtendedRepresentedAmbient p hp R).Points A :=
  (rankTwoSection51BaseChangedTensorStabilizerRepresentedMulEquiv p hp A).trans
    (AffineGroupHopf.pointsBaseChangeEquiv
      (representedClosureModel p hp).ambient R A).symm

/-- At every dependent `R`-algebra, the genuine stabilizer of the
scalar-extended arbitrary lattice is the point group of the scalar-extended
represented rank-two ambient group.  This is the component equivalence needed
for the arbitrary-lattice represented functor. -/
noncomputable def
    rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedMulEquiv
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [Algebra (IntLocalizedAt p hp) R]
    (A : Type) [CommRing A] [Algebra R A]
    [Algebra (IntLocalizedAt p hp) A]
    [IsScalarTower (IntLocalizedAt p hp) R A]
    (M : Type) [AddCommGroup M] [Module R M]
    (e : Module.Basis (Fin 2) R M) :
    rankTwoSection51ArbitraryBasedLatticeTensorStabilizerSubgroup R A M ≃*
      (rankTwoSection51ScalarExtendedRepresentedAmbient p hp R).Points A :=
  (rankTwoSection51ArbitraryBasedLatticeTensorStabilizerEquivCoordinate
      p hp R A M e).trans
    (rankTwoSection51ScalarExtendedTensorStabilizerRepresentedMulEquiv
      p hp R A)

/-- A based free rank-two lattice is identified, at its base ring, with the
points of the actual represented scalar extension over that ring.  Basis
transport supplies the first factor; the Hopf tensor-Hom adjunction supplies
the represented target. -/
noncomputable def
    rankTwoSection51FreeModuleTensorStabilizerScalarExtendedRepresentedMulEquiv
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M) :
    rankTwoSection51FreeModuleTensorStabilizerSubgroup p hp R M ≃*
      (rankTwoSection51ScalarExtendedRepresentedAmbient p hp R).Points R :=
  (rankTwoSection51FreeModuleTensorStabilizerRepresentedMulEquiv
      p hp R M e).trans
    (AffineGroupHopf.pointsBaseChangeEquiv
      (representedClosureModel p hp).ambient R R).symm

/-- The represented image of the arbitrary based rank-two identity-tensor
stabilizer is the whole ambient rank-two group.  Unlike the former
fixed-standard-subgroup premise, this equality is taken after conjugating the
actual lattice through its chosen basis, so it is the pointwise image statement
needed for the arbitrary-lattice schematic-closure comparison. -/
theorem rankTwoSection51FreeModuleTensorStabilizerRepresentedHom_range_eq_univ
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M) :
    Set.range
        (rankTwoSection51FreeModuleTensorStabilizerRepresentedHom
          p hp R M e) = Set.univ := by
  exact Set.range_eq_univ.mpr
    (rankTwoSection51FreeModuleTensorStabilizerRepresentedHom_surjective
      p hp R M e)

/-- The multiplicative represented map is exactly the basis-matrix point
constructed from the arbitrary-lattice similitude equivalence. -/
theorem rankTwoSection51FreeModuleTensorStabilizerRepresentedHom_apply
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M)
    (g : rankTwoSection51FreeModuleTensorStabilizerSubgroup p hp R M) :
    rankTwoSection51FreeModuleTensorStabilizerRepresentedHom p hp R M e g =
      rankTwoSection51FreeModuleTensorStabilizerRepresentedPoint
        p hp R R (AlgHom.id (IntLocalizedAt p hp) R) M e g := by
  apply (StandardModularZariskiClosure.pointsLinearEquiv
    (IntLocalizedAt p hp) R).injective
  apply LinearEquiv.ext
  intro x
  ext i
  have hmatrix_repr : (e.repr (g.1.toLinearMap (e.equivFun.symm x))) i =
      (rankTwoBasisMatrix R M e g.1).mulVec x i := by
    have hbasis : rankTwoBasisMatrix R M e g.1.toLinearMap =
        (LinearMap.toMatrix e e) g.1.toLinearMap := by
      ext a b
      simp only [rankTwoBasisMatrix, LinearMap.toMatrix_apply]
    have hrepr := LinearMap.toMatrix_mulVec_repr e e g.1.toLinearMap
      (e.equivFun.symm x)
    have hx : ⇑(e.repr (e.equivFun.symm x)) = x :=
      e.equivFun.apply_symm_apply x
    rw [hx] at hrepr
    rw [hbasis]
    exact congrFun hrepr.symm i
  have hmatrix : e.equivFun (g.1 (e.equivFun.symm x)) i =
      (rankTwoBasisMatrix R M e g.1).mulVec x i := by
    change (e.repr (g.1.toLinearMap (e.equivFun.symm x))) i = _
    exact hmatrix_repr
  simp [rankTwoSection51FreeModuleTensorStabilizerRepresentedHom,
    rankTwoSection51FreeModuleTensorStabilizerRepresentedPoint,
    baseChangedLinearAutomorphismsEquivRepresentedAmbientPoints,
    rankTwoSection51FreeModuleTensorStabilizerMulEquivSimilitudes_coe,
    rankTwoBasisMatrixMappedGL2Point_coe,
    Matrix.GeneralLinearGroup.toLin]
  have hcancel := (StandardModularZariskiClosure.pointsLinearEquiv
    (IntLocalizedAt p hp) R).apply_symm_apply
      (e.equivFun.symm.trans (g.1.trans e.equivFun))
  calc
    _ = (e.equivFun.symm.trans (g.1.trans e.equivFun)) x i :=
      congrFun (LinearEquiv.congr_fun hcancel x) i
    _ = _ := by simpa using! hmatrix

/-- The represented multiplicative equivalence agrees pointwise with the
naturally constructed basis-matrix point of the arbitrary lattice. -/
theorem rankTwoSection51FreeModuleTensorStabilizerRepresentedMulEquiv_apply
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M)
    (g : rankTwoSection51FreeModuleTensorStabilizerSubgroup p hp R M) :
    rankTwoSection51FreeModuleTensorStabilizerRepresentedMulEquiv
        p hp R M e g =
      rankTwoSection51FreeModuleTensorStabilizerRepresentedPoint
        p hp R R (AlgHom.id (IntLocalizedAt p hp) R) M e g := by
  rw [← rankTwoSection51FreeModuleTensorStabilizerRepresentedHom_apply
    p hp R M e g]
  rfl

/-- The arbitrary-lattice equivalence with the genuine scalar-extended
represented group is pointwise the natural basis-matrix represented point,
transported across Hopf base change.  This is the compatibility needed to use
the scalar-extended group itself as the schematic closure model. -/
theorem
    rankTwoSection51FreeModuleTensorStabilizerScalarExtendedRepresentedMulEquiv_apply
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M)
    (g : rankTwoSection51FreeModuleTensorStabilizerSubgroup p hp R M) :
    rankTwoSection51FreeModuleTensorStabilizerScalarExtendedRepresentedMulEquiv
        p hp R M e g =
      (AffineGroupHopf.pointsBaseChangeEquiv
          (representedClosureModel p hp).ambient R R).symm
        (rankTwoSection51FreeModuleTensorStabilizerRepresentedPoint
          p hp R R (AlgHom.id (IntLocalizedAt p hp) R) M e g) := by
  change
    (AffineGroupHopf.pointsBaseChangeEquiv
        (representedClosureModel p hp).ambient R R).symm
        (rankTwoSection51FreeModuleTensorStabilizerRepresentedMulEquiv
          p hp R M e g) = _
  rw [
    rankTwoSection51FreeModuleTensorStabilizerRepresentedMulEquiv_apply
      p hp R M e g]

/-- The inverse of the arbitrary-lattice equivalence with the genuine
scalar-extended affine group recovers the original stabilizer point from its
natural basis-matrix realization.  This is the inverse-side compatibility
needed when the scalar-extended component equivalences are assembled into a
natural represented-group equivalence. -/
theorem
    rankTwoSection51FreeModuleTensorStabilizerScalarExtendedRepresentedMulEquiv_symm_apply
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M)
    (g : rankTwoSection51FreeModuleTensorStabilizerSubgroup p hp R M) :
    (rankTwoSection51FreeModuleTensorStabilizerScalarExtendedRepresentedMulEquiv
        p hp R M e).symm
      ((AffineGroupHopf.pointsBaseChangeEquiv
          (representedClosureModel p hp).ambient R R).symm
        (rankTwoSection51FreeModuleTensorStabilizerRepresentedPoint
          p hp R R (AlgHom.id (IntLocalizedAt p hp) R) M e g)) = g := by
  rw [
    ← rankTwoSection51FreeModuleTensorStabilizerScalarExtendedRepresentedMulEquiv_apply
      p hp R M e g]
  exact
    (rankTwoSection51FreeModuleTensorStabilizerScalarExtendedRepresentedMulEquiv
      p hp R M e).symm_apply_apply g

/-- The inverse of the arbitrary-lattice represented equivalence recovers the
original identity-tensor stabilizer point from its natural basis-matrix
realization.  This is the inverse-side point identification needed when the
objectwise equivalence is promoted to a natural represented-group
equivalence. -/
theorem rankTwoSection51FreeModuleTensorStabilizerRepresentedMulEquiv_symm_apply
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M)
    (g : rankTwoSection51FreeModuleTensorStabilizerSubgroup p hp R M) :
    (rankTwoSection51FreeModuleTensorStabilizerRepresentedMulEquiv
        p hp R M e).symm
      (rankTwoSection51FreeModuleTensorStabilizerRepresentedPoint
        p hp R R (AlgHom.id (IntLocalizedAt p hp) R) M e g) = g := by
  rw [← rankTwoSection51FreeModuleTensorStabilizerRepresentedMulEquiv_apply
    p hp R M e g]
  exact (rankTwoSection51FreeModuleTensorStabilizerRepresentedMulEquiv
    p hp R M e).symm_apply_apply g

/-- The arbitrary-lattice represented equivalence is compatible with scalar
extension.  Thus its value at the lattice ring is the base point of the
natural represented family over every `R`-algebra, rather than merely an
isolated multiplicative bijection on `R`-points. -/
theorem rankTwoSection51FreeModuleTensorStabilizerRepresentedMulEquiv_mapAlg
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (A : Type) [CommRing A] [Algebra (IntLocalizedAt p hp) A]
    (f : R →ₐ[IntLocalizedAt p hp] A)
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M)
    (g : rankTwoSection51FreeModuleTensorStabilizerSubgroup p hp R M) :
    AffineGroupHopf.Points.mapAlg (representedClosureModel p hp).ambient f
        (rankTwoSection51FreeModuleTensorStabilizerRepresentedMulEquiv
          p hp R M e g) =
      rankTwoSection51FreeModuleTensorStabilizerRepresentedPoint
        p hp R A f M e g := by
  rw [rankTwoSection51FreeModuleTensorStabilizerRepresentedMulEquiv_apply]
  exact rankTwoSection51FreeModuleTensorStabilizerRepresentedPoint_natural
    p hp R A f M e g

/-- Scalar extension of an arbitrary represented ambient point is recovered
from the unique arbitrary-lattice stabilizer point lying over it.  Together
with the forward naturality theorem, this supplies naturality on both sides
of the objectwise represented equivalence. -/
theorem rankTwoSection51FreeModuleTensorStabilizerRepresentedMulEquiv_symm_mapAlg
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (A : Type) [CommRing A] [Algebra (IntLocalizedAt p hp) A]
    (f : R →ₐ[IntLocalizedAt p hp] A)
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M)
    (x : (representedClosureModel p hp).ambient.Points R) :
    AffineGroupHopf.Points.mapAlg (representedClosureModel p hp).ambient f x =
      rankTwoSection51FreeModuleTensorStabilizerRepresentedPoint
        p hp R A f M e
          ((rankTwoSection51FreeModuleTensorStabilizerRepresentedMulEquiv
            p hp R M e).symm x) := by
  let E := rankTwoSection51FreeModuleTensorStabilizerRepresentedMulEquiv
    p hp R M e
  calc
    AffineGroupHopf.Points.mapAlg
          (representedClosureModel p hp).ambient f x =
        AffineGroupHopf.Points.mapAlg
          (representedClosureModel p hp).ambient f (E (E.symm x)) :=
      congrArg
        (AffineGroupHopf.Points.mapAlg
          (representedClosureModel p hp).ambient f)
        (E.apply_symm_apply x).symm
    _ = rankTwoSection51FreeModuleTensorStabilizerRepresentedPoint
          p hp R A f M e (E.symm x) :=
      rankTwoSection51FreeModuleTensorStabilizerRepresentedMulEquiv_mapAlg
        p hp R A f M e (E.symm x)

/-- The represented rank-two Section 5.1 tensor family is genuinely finite as
a set of mixed tensors. -/
theorem rankTwoSection51TensorFamily_range_finite :
    (Set.range rankTwoSection51TensorFamily).Finite :=
  Set.finite_range _

/-- Scalar extension packages the arbitrary-lattice represented point family
as a genuine group-valued morphism.  This is the forward natural morphism
needed to promote the objectwise stabilizer equivalence to a represented-group
equivalence. -/
noncomputable def
    rankTwoSection51FreeModuleTensorStabilizerRepresentedPointHom
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (S : Type) [CommRing S] [Algebra (IntLocalizedAt p hp) S]
    (f : R →ₐ[IntLocalizedAt p hp] S)
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M) :
    rankTwoSection51FreeModuleTensorStabilizerSubgroup p hp R M →*
      (representedClosureModel p hp).ambient.Points S :=
  (AffineGroupHopf.Points.mapAlg (representedClosureModel p hp).ambient f).comp
    (rankTwoSection51FreeModuleTensorStabilizerRepresentedHom p hp R M e)

/-- The scalar-extended morphism has exactly the basis-matrix point family as
its underlying map.  Thus its group laws are laws of the represented points
used by the arbitrary-lattice construction, rather than only of an auxiliary
map. -/
theorem rankTwoSection51FreeModuleTensorStabilizerRepresentedPointHom_apply
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (S : Type) [CommRing S] [Algebra (IntLocalizedAt p hp) S]
    (f : R →ₐ[IntLocalizedAt p hp] S)
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M)
    (g : rankTwoSection51FreeModuleTensorStabilizerSubgroup p hp R M) :
    rankTwoSection51FreeModuleTensorStabilizerRepresentedPointHom
        p hp R S f M e g =
      rankTwoSection51FreeModuleTensorStabilizerRepresentedPoint
        p hp R S f M e g := by
  calc
    _ = (AffineGroupHopf.Points.mapAlg
          (representedClosureModel p hp).ambient f)
        (rankTwoSection51FreeModuleTensorStabilizerRepresentedHom
          p hp R M e g) := rfl
    _ = (AffineGroupHopf.Points.mapAlg
          (representedClosureModel p hp).ambient f)
        (rankTwoSection51FreeModuleTensorStabilizerRepresentedPoint
          p hp R R (AlgHom.id (IntLocalizedAt p hp) R) M e g) := by
      rw [rankTwoSection51FreeModuleTensorStabilizerRepresentedHom_apply]
    _ = _ := rankTwoSection51FreeModuleTensorStabilizerRepresentedPoint_natural
      p hp R S f M e g

/-- The coordinate realization of the tensor stabilizer after an arbitrary
base change.  A chosen basis of the original rank-two lattice identifies its
scalar extension with `Fin 2 → S`; this is therefore the genuine objectwise
stabilizer component, not the image of the fixed `R`-points in `S`-points. -/
abbrev rankTwoSection51BaseChangedFreeModuleTensorStabilizerComponent
    (p : ℕ) (hp : p.Prime)
    (S : Type) [CommRing S]
    [Algebra (IntLocalizedAt p hp) S] : Type :=
  rankTwoSection51BaseChangedTensorStabilizerSubgroup p hp S

/-- In basis coordinates, every base-changed rank-two tensor stabilizer
component is multiplicatively equivalent to the represented ambient group.
Unlike scalar extension of the fixed source points, this equivalence has all
`S`-valued stabilizer points as its source. -/
noncomputable def
    rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv
    (p : ℕ) (hp : p.Prime)
    (S : Type) [CommRing S]
    [Algebra (IntLocalizedAt p hp) S] :
    rankTwoSection51BaseChangedFreeModuleTensorStabilizerComponent p hp S ≃*
      (representedClosureModel p hp).ambient.Points S :=
  rankTwoSection51BaseChangedTensorStabilizerRepresentedMulEquiv p hp S

/-- Coefficient extension on the genuine all-points tensor-stabilizer
components.  It is transported through the represented ambient group, whose
point functor already carries the canonical algebra base-change map. -/
noncomputable def rankTwoSection51BaseChangedFreeModuleTensorStabilizerMap
    (p : ℕ) (hp : p.Prime)
    (S : Type) [CommRing S] [Algebra (IntLocalizedAt p hp) S]
    (T : Type) [CommRing T] [Algebra (IntLocalizedAt p hp) T]
    (f : S →ₐ[IntLocalizedAt p hp] T) :
    rankTwoSection51BaseChangedFreeModuleTensorStabilizerComponent p hp S →*
      rankTwoSection51BaseChangedFreeModuleTensorStabilizerComponent p hp T :=
  (rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv
      p hp T).symm.toMonoidHom.comp
    ((AffineGroupHopf.Points.mapAlg (representedClosureModel p hp).ambient f).comp
      (rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv
        p hp S).toMonoidHom)

/-- The all-points tensor-stabilizer equivalence commutes with extension of
coefficients.  This is the naturality square needed to promote the objectwise
equivalences to an equivalence of represented group functors. -/
theorem rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv_natural
    (p : ℕ) (hp : p.Prime)
    (S : Type) [CommRing S] [Algebra (IntLocalizedAt p hp) S]
    (T : Type) [CommRing T] [Algebra (IntLocalizedAt p hp) T]
    (f : S →ₐ[IntLocalizedAt p hp] T)
    (g : rankTwoSection51BaseChangedFreeModuleTensorStabilizerComponent p hp S) :
    rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv p hp T
        (rankTwoSection51BaseChangedFreeModuleTensorStabilizerMap p hp S T f g) =
      (AffineGroupHopf.Points.mapAlg (representedClosureModel p hp).ambient f)
        (rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv
          p hp S g) := by
  exact (rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv
    p hp T).apply_symm_apply _

/-- Naturality of the all-points tensor-stabilizer equivalence as an equality
of group homomorphisms.  This is the morphism-level square used to assemble
the componentwise multiplicative equivalences into a natural represented
group-functor equivalence. -/
theorem
    rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv_natural_hom
    (p : ℕ) (hp : p.Prime)
    (S : Type) [CommRing S] [Algebra (IntLocalizedAt p hp) S]
    (T : Type) [CommRing T] [Algebra (IntLocalizedAt p hp) T]
    (f : S →ₐ[IntLocalizedAt p hp] T) :
    (rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv
        p hp T).toMonoidHom.comp
        (rankTwoSection51BaseChangedFreeModuleTensorStabilizerMap p hp S T f) =
      (AffineGroupHopf.Points.mapAlg (representedClosureModel p hp).ambient f).comp
        (rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv
          p hp S).toMonoidHom := by
  apply MonoidHom.ext
  intro g
  exact
    rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv_natural
      p hp S T f g

/-- The inverse componentwise equivalences commute with extension of
coefficients.  This is the inverse naturality square paired with
`rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv_natural_hom`;
together they identify the genuine all-points tensor-stabilizer functor with
the represented ambient group functor in both directions. -/
theorem
    rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv_symm_natural
    (p : ℕ) (hp : p.Prime)
    (S : Type) [CommRing S] [Algebra (IntLocalizedAt p hp) S]
    (T : Type) [CommRing T] [Algebra (IntLocalizedAt p hp) T]
    (f : S →ₐ[IntLocalizedAt p hp] T)
    (g : (representedClosureModel p hp).ambient.Points S) :
    rankTwoSection51BaseChangedFreeModuleTensorStabilizerMap p hp S T f
        ((rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv
          p hp S).symm g) =
      (rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv
        p hp T).symm
        ((AffineGroupHopf.Points.mapAlg (representedClosureModel p hp).ambient f) g) := by
  apply (rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv
    p hp T).injective
  rw [
    rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv_natural,
    (rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv
      p hp S).apply_symm_apply,
    (rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv
      p hp T).apply_symm_apply]

/-- Extension of coefficients along the identity algebra map acts identically
on the genuine all-points tensor-stabilizer component.  This is the identity
law needed to make the transported component maps into a group-valued
functor, before packaging the natural represented-group equivalence. -/
theorem rankTwoSection51BaseChangedFreeModuleTensorStabilizerMap_id
    (p : ℕ) (hp : p.Prime)
    (S : Type) [CommRing S] [Algebra (IntLocalizedAt p hp) S] :
    rankTwoSection51BaseChangedFreeModuleTensorStabilizerMap p hp S S
        (AlgHom.id (IntLocalizedAt p hp) S) = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro g
  apply (rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv
    p hp S).injective
  rw [rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv_natural]
  rfl

/-- Successive scalar extensions on genuine all-points tensor-stabilizer
components agree with extension along the composite algebra map.  Together
with the identity law, this supplies the functor laws needed to package the
componentwise represented equivalences as a natural group-functor
equivalence. -/
theorem rankTwoSection51BaseChangedFreeModuleTensorStabilizerMap_comp
    (p : ℕ) (hp : p.Prime)
    (S : Type) [CommRing S] [Algebra (IntLocalizedAt p hp) S]
    (T : Type) [CommRing T] [Algebra (IntLocalizedAt p hp) T]
    (U : Type) [CommRing U] [Algebra (IntLocalizedAt p hp) U]
    (f : S →ₐ[IntLocalizedAt p hp] T)
    (g : T →ₐ[IntLocalizedAt p hp] U) :
    rankTwoSection51BaseChangedFreeModuleTensorStabilizerMap p hp S U (g.comp f) =
      (rankTwoSection51BaseChangedFreeModuleTensorStabilizerMap p hp T U g).comp
        (rankTwoSection51BaseChangedFreeModuleTensorStabilizerMap p hp S T f) := by
  apply MonoidHom.ext
  intro x
  apply (rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv
    p hp U).injective
  rw [rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv_natural]
  change _ =
    rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv p hp U
      (rankTwoSection51BaseChangedFreeModuleTensorStabilizerMap p hp T U g
        (rankTwoSection51BaseChangedFreeModuleTensorStabilizerMap p hp S T f x))
  rw [rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv_natural]
  rw [rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv_natural]
  rfl

/-- The genuine all-points identity-tensor stabilizer, with coefficient
extension as its action on morphisms.  The preceding identity and composition
laws make the scalar-extended components into an actual group-valued functor;
this is the source functor for the natural represented-group equivalence. -/
noncomputable def rankTwoSection51BaseChangedFreeModuleTensorStabilizerFunctor
    (p : ℕ) (hp : p.Prime) :
    CategoryTheory.Functor (CommAlgCat (IntLocalizedAt p hp)) GrpCat where
  obj S := GrpCat.of
    (rankTwoSection51BaseChangedFreeModuleTensorStabilizerComponent p hp S)
  map {S T} f := GrpCat.ofHom
    (rankTwoSection51BaseChangedFreeModuleTensorStabilizerMap
      p hp S T f.hom)
  map_id S := by
    apply GrpCat.hom_ext
    simpa using!
      (rankTwoSection51BaseChangedFreeModuleTensorStabilizerMap_id p hp S)
  map_comp f g := by
    apply GrpCat.hom_ext
    simpa using!
      (rankTwoSection51BaseChangedFreeModuleTensorStabilizerMap_comp
        p hp _ _ _ f.hom g.hom)

/-- The represented ambient affine group's functor of points over
`ℤ_(p)`.  This is the represented target of the genuine all-points
tensor-stabilizer functor, not merely its group of points over one ring. -/
noncomputable abbrev rankTwoSection51RepresentedAmbientPointsFunctor
    (p : ℕ) (hp : p.Prime) :
    CategoryTheory.Functor (CommAlgCat (IntLocalizedAt p hp)) GrpCat :=
  AffineGroupHopf.pointsFunctor (representedClosureModel p hp).ambient

/-- The base-changed identity-tensor stabilizer is naturally equivalent to
the functor of points of the represented ambient affine group.  Every
commutative `ℤ_(p)`-algebra contributes its full stabilizer component, and the
equivalence commutes with every coefficient-extension map. -/
noncomputable def
    rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedNatIso
    (p : ℕ) (hp : p.Prime) :
    rankTwoSection51BaseChangedFreeModuleTensorStabilizerFunctor p hp ≅
      rankTwoSection51RepresentedAmbientPointsFunctor p hp where
  hom :=
    { app := fun S => GrpCat.ofHom
        (rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv
          p hp S).toMonoidHom
      naturality := by
        intro S T f
        apply GrpCat.hom_ext
        exact
          rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv_natural_hom
            p hp S T f.hom }
  inv :=
    { app := fun S => GrpCat.ofHom
        (rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv
          p hp S).symm.toMonoidHom
      naturality := by
        intro S T f
        apply GrpCat.hom_ext
        apply MonoidHom.ext
        intro y
        change
          (rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv
              p hp T).symm
              ((AffineGroupHopf.Points.mapAlg
                (representedClosureModel p hp).ambient f.hom) y) =
            rankTwoSection51BaseChangedFreeModuleTensorStabilizerMap
              p hp S T f.hom
              ((rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv
                p hp S).symm y)
        apply
          (rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv
            p hp T).injective
        rw [rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv_natural]
        rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] }
  hom_inv_id := by
    ext S x
    exact
      (rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv
        p hp S).symm_apply_apply x
  inv_hom_id := by
    ext S x
    exact
      (rankTwoSection51BaseChangedFreeModuleTensorStabilizerRepresentedMulEquiv
        p hp S).apply_symm_apply x

/-- The arbitrary-lattice component equivalence over a plain dependent
`R`-algebra.  Its `ℤ_(p)`-algebra structure is the canonical composite through
`R`; the explicit scalar-tower proof keeps this construction local and avoids
introducing a competing global algebra instance. -/
noncomputable def
    rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedMulEquivOverRAlg
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (A : Type) [CommRing A] [Algebra R A]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M) :
    rankTwoSection51ArbitraryBasedLatticeTensorStabilizerSubgroup R A M ≃*
      (rankTwoSection51ScalarExtendedRepresentedAmbient p hp R).Points A := by
  letI : Algebra (IntLocalizedAt p hp) A :=
    ((algebraMap R A).comp
      (algebraMap (IntLocalizedAt p hp) R)).toAlgebra
  letI : IsScalarTower (IntLocalizedAt p hp) R A :=
    IsScalarTower.of_algebraMap_eq' rfl
  exact
    rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedMulEquiv
      p hp R A M e

/-- On every dependent `R`-algebra, the represented image of the genuine
arbitrary-lattice identity-tensor stabilizer is the whole scalar-extended
rank-two ambient group.  This is the pointwise image calculation used in the
schematic-closure identification. -/
theorem
    rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresented_image_eq_univ
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (A : Type) [CommRing A] [Algebra R A]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M) :
    rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedMulEquivOverRAlg
          p hp R A M e ''
        (Set.univ : Set
          (rankTwoSection51ArbitraryBasedLatticeTensorStabilizerSubgroup R A M)) =
      Set.univ := by
  exact Set.image_univ_of_surjective
    (rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedMulEquivOverRAlg
      p hp R A M e).surjective

/-- Extension of coefficients between two dependent `R`-algebras transports
the genuine arbitrary-lattice identity-tensor stabilizer.  The definition is
the unique transport induced by the represented ambient group, so its source
and target retain the actual scalar-extended lattices `A ⊗[R] M` and
`B ⊗[R] M` rather than replacing them by coordinate copies. -/
noncomputable def
    rankTwoSection51ArbitraryBasedLatticeTensorStabilizerMap
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (A : Type) [CommRing A] [Algebra R A]
    (B : Type) [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B)
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M) :
    rankTwoSection51ArbitraryBasedLatticeTensorStabilizerSubgroup R A M →*
      rankTwoSection51ArbitraryBasedLatticeTensorStabilizerSubgroup R B M :=
  (rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedMulEquivOverRAlg
      p hp R B M e).symm.toMonoidHom.comp
    ((AffineGroupHopf.Points.mapAlg
        (rankTwoSection51ScalarExtendedRepresentedAmbient p hp R) f).comp
      (rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedMulEquivOverRAlg
        p hp R A M e).toMonoidHom)

/-- The arbitrary-lattice represented equivalences commute with extension of
coefficients between dependent `R`-algebras. -/
theorem
    rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedMulEquiv_natural
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (A : Type) [CommRing A] [Algebra R A]
    (B : Type) [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B)
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M)
    (x : rankTwoSection51ArbitraryBasedLatticeTensorStabilizerSubgroup R A M) :
    rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedMulEquivOverRAlg
        p hp R B M e
        (rankTwoSection51ArbitraryBasedLatticeTensorStabilizerMap
          p hp R A B f M e x) =
      AffineGroupHopf.Points.mapAlg
        (rankTwoSection51ScalarExtendedRepresentedAmbient p hp R) f
        (rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedMulEquivOverRAlg
          p hp R A M e x) := by
  exact
    (rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedMulEquivOverRAlg
      p hp R B M e).apply_symm_apply _

/-- The inverse arbitrary-lattice component equivalences commute with
extension of coefficients. -/
theorem
    rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedMulEquiv_symm_natural
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (A : Type) [CommRing A] [Algebra R A]
    (B : Type) [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B)
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M)
    (x : (rankTwoSection51ScalarExtendedRepresentedAmbient p hp R).Points A) :
    rankTwoSection51ArbitraryBasedLatticeTensorStabilizerMap
        p hp R A B f M e
        ((rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedMulEquivOverRAlg
          p hp R A M e).symm x) =
      (rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedMulEquivOverRAlg
        p hp R B M e).symm
        (AffineGroupHopf.Points.mapAlg
          (rankTwoSection51ScalarExtendedRepresentedAmbient p hp R) f x) := by
  apply
    (rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedMulEquivOverRAlg
      p hp R B M e).injective
  rw [rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedMulEquiv_natural]
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

/-- Extension along the identity `R`-algebra map fixes the genuine
arbitrary-lattice stabilizer. -/
theorem rankTwoSection51ArbitraryBasedLatticeTensorStabilizerMap_id
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (A : Type) [CommRing A] [Algebra R A]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M) :
    rankTwoSection51ArbitraryBasedLatticeTensorStabilizerMap
        p hp R A A (AlgHom.id R A) M e = MonoidHom.id _ := by
  apply MonoidHom.ext
  intro x
  apply
    (rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedMulEquivOverRAlg
      p hp R A M e).injective
  rw [rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedMulEquiv_natural]
  rfl

/-- Successive coefficient extensions of the genuine arbitrary-lattice
stabilizer agree with extension along the composite map. -/
theorem rankTwoSection51ArbitraryBasedLatticeTensorStabilizerMap_comp
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (A : Type) [CommRing A] [Algebra R A]
    (B : Type) [CommRing B] [Algebra R B]
    (C : Type) [CommRing C] [Algebra R C]
    (f : A →ₐ[R] B) (g : B →ₐ[R] C)
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M) :
    rankTwoSection51ArbitraryBasedLatticeTensorStabilizerMap
        p hp R A C (g.comp f) M e =
      (rankTwoSection51ArbitraryBasedLatticeTensorStabilizerMap
        p hp R B C g M e).comp
        (rankTwoSection51ArbitraryBasedLatticeTensorStabilizerMap
          p hp R A B f M e) := by
  apply MonoidHom.ext
  intro x
  apply
    (rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedMulEquivOverRAlg
      p hp R C M e).injective
  rw [rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedMulEquiv_natural]
  change _ =
    rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedMulEquivOverRAlg
      p hp R C M e
      (rankTwoSection51ArbitraryBasedLatticeTensorStabilizerMap
        p hp R B C g M e
        (rankTwoSection51ArbitraryBasedLatticeTensorStabilizerMap
          p hp R A B f M e x))
  rw [rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedMulEquiv_natural]
  rw [rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedMulEquiv_natural]
  rfl

/-- The genuine arbitrary-lattice identity-tensor stabilizers on `A ⊗[R] M`,
functorial in the dependent `R`-algebra `A`. -/
noncomputable def
    rankTwoSection51ArbitraryBasedLatticeTensorStabilizerFunctor
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M) :
    CategoryTheory.Functor (CommAlgCat R) GrpCat where
  obj A := GrpCat.of
    (rankTwoSection51ArbitraryBasedLatticeTensorStabilizerSubgroup R A M)
  map {A B} f := GrpCat.ofHom
    (rankTwoSection51ArbitraryBasedLatticeTensorStabilizerMap
      p hp R A B f.hom M e)
  map_id A := by
    apply GrpCat.hom_ext
    simpa using!
      (rankTwoSection51ArbitraryBasedLatticeTensorStabilizerMap_id
        p hp R A M e)
  map_comp f g := by
    apply GrpCat.hom_ext
    simpa using!
      (rankTwoSection51ArbitraryBasedLatticeTensorStabilizerMap_comp
        p hp R _ _ _ f.hom g.hom M e)

/-- The functor of points of the represented ambient group after base change
from `ℤ_(p)` to the arbitrary faithfully flat integral base `R`. -/
noncomputable abbrev
    rankTwoSection51ScalarExtendedRepresentedAmbientPointsFunctor
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R] :
    CategoryTheory.Functor (CommAlgCat R) GrpCat :=
  AffineGroupHopf.pointsFunctor
    (rankTwoSection51ScalarExtendedRepresentedAmbient p hp R)

-- Mathlib v4.31: elaborating the naturality fields needs a deeper recursion limit.
set_option maxRecDepth 8000 in
/-- The genuine stabilizers of the scalar-extended arbitrary lattice are
naturally equivalent to the represented points of the base-changed ambient
affine group. -/
noncomputable def
    rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedNatIso
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M) :
    rankTwoSection51ArbitraryBasedLatticeTensorStabilizerFunctor
        p hp R M e ≅
      rankTwoSection51ScalarExtendedRepresentedAmbientPointsFunctor p hp R where
  hom :=
    { app := fun A => GrpCat.ofHom
        (rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedMulEquivOverRAlg
          p hp R A M e).toMonoidHom
      naturality := by
        intro A B f
        apply GrpCat.hom_ext
        apply MonoidHom.ext
        intro x
        exact
          rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedMulEquiv_natural
            p hp R A B f.hom M e x }
  inv :=
    { app := fun A => GrpCat.ofHom
        (rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedMulEquivOverRAlg
          p hp R A M e).symm.toMonoidHom
      naturality := by
        intro A B f
        apply GrpCat.hom_ext
        apply MonoidHom.ext
        intro x
        exact
          (rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedMulEquiv_symm_natural
            p hp R A B f.hom M e x).symm }
  hom_inv_id := by
    ext A x
    exact
      (rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedMulEquivOverRAlg
        p hp R A M e).symm_apply_apply x
  inv_hom_id := by
    ext A x
    exact
      (rankTwoSection51ArbitraryBasedLatticeTensorStabilizerRepresentedMulEquivOverRAlg
        p hp R A M e).apply_symm_apply x

/-- The narrow rank-two Corollary 5.8.6 boundary used at the modular indices.
The good-embedding clause is the actual Va3 §4.3.5 kernel-and-contraction
condition from `Va3RankTwoGoodEmbedding`; the reductive-closure clause remains
the exact represented modular closure constructed in this module. -/
noncomputable def rankTwoBoundary : GoodEmbeddingBoundary.{0} where
  IsReductiveZariskiClosureWithRespectTo := fun ctx =>
    GoodLatticeSourceContext.HasReductiveGL2RepresentedClosure ctx
  IsGoodEmbeddingWithRespectTo := fun embedding =>
    Va3RankTwoGoodEmbedding.IsGoodEmbedding embedding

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

/-- The schematic stabilizer of the identity mixed tensor is the full
represented integral group after every localized-base change, and its fixed
represented closure has reductive geometric fibres after every algebraically
closed field base change. -/
theorem rankTwoSection51IdentityTensorStabilizer_hasUniversalReductiveClosure
    (p : ℕ) (hp : p.Prime) :
    (∀ (A : Type) [CommRing A] [Algebra (IntLocalizedAt p hp) A],
      (↑(representedIdentityTensorStabilizer p hp A) :
          Set ((representedClosureModel p hp).ambient.Points A)) = Set.univ) ∧
      (representedClosureModel p hp).HasReductiveGL2GeometricFibres := by
  constructor
  · intro A _ _
    rw [representedIdentityTensorStabilizer_carrier_eq_image,
      baseChangedIdentityTensorStabilizer_image_eq_representedAmbientPoints]
  · dsimp [GoodLatticeSourceContext.RepresentedClosureModel.HasReductiveGL2GeometricFibres]
    intro K _ _ _
    letI : Algebra (StandardModularZariskiClosure.input p hp).R K := by
      change Algebra (IntLocalizedAt p hp) K
      infer_instance
    refine ⟨StandardModularZariskiClosure.closureFibreEquiv p hp K, ?_⟩
    exact StandardModularClosureGeometricReductivity.exactClosure_hasReductiveGeometricFibres
      p hp K

/-- The actual modular embedding satisfies the source-faithful rank-two
kernel-and-contraction condition for every prime.  The lower bound is retained
in this API because Corollary 5.8.6 consumes it at the surrounding boundary. -/
theorem embedding_isGoodWithRespectTo
    (p : ℕ) (hp : p.Prime) (_five_le_p : 5 ≤ p) :
    rankTwoBoundary.IsGoodEmbeddingWithRespectTo
      (ModularCurveGoodLattice.context p hp).embedding :=
  Va3RankTwoGoodEmbedding.StandardModular.isGoodEmbedding p hp

/-- The arbitrary-lattice represented point is multiplicative after every
scalar extension.  Together with its scalar-extension naturality, this is the
group-valued compatibility needed to promote the point family to a natural
represented-group equivalence. -/
theorem rankTwoSection51FreeModuleTensorStabilizerRepresentedPoint_mul
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (A : Type) [CommRing A] [Algebra (IntLocalizedAt p hp) A]
    (f : R →ₐ[IntLocalizedAt p hp] A)
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M)
    (g h : rankTwoSection51FreeModuleTensorStabilizerSubgroup p hp R M) :
    rankTwoSection51FreeModuleTensorStabilizerRepresentedPoint
        p hp R A f M e (g * h) =
      rankTwoSection51FreeModuleTensorStabilizerRepresentedPoint
          p hp R A f M e g *
        rankTwoSection51FreeModuleTensorStabilizerRepresentedPoint
          p hp R A f M e h := by
  rw [← rankTwoSection51FreeModuleTensorStabilizerRepresentedPoint_natural
    p hp R A f M e (g * h)]
  rw [← rankTwoSection51FreeModuleTensorStabilizerRepresentedPoint_natural
    p hp R A f M e g]
  rw [← rankTwoSection51FreeModuleTensorStabilizerRepresentedPoint_natural
    p hp R A f M e h]
  rw [← rankTwoSection51FreeModuleTensorStabilizerRepresentedMulEquiv_apply
    p hp R M e]
  rw [← rankTwoSection51FreeModuleTensorStabilizerRepresentedMulEquiv_apply
    p hp R M e g]
  rw [← rankTwoSection51FreeModuleTensorStabilizerRepresentedMulEquiv_apply
    p hp R M e h]
  rw [map_mul
    (rankTwoSection51FreeModuleTensorStabilizerRepresentedMulEquiv
      p hp R M e) g h]
  exact map_mul
    (AffineGroupHopf.Points.mapAlg (representedClosureModel p hp).ambient f)
    (rankTwoSection51FreeModuleTensorStabilizerRepresentedMulEquiv
      p hp R M e g)
    (rankTwoSection51FreeModuleTensorStabilizerRepresentedMulEquiv
      p hp R M e h)

/-- The arbitrary-lattice represented point sends the identity stabilizer to
the identity after every scalar extension.  Together with
`rankTwoSection51FreeModuleTensorStabilizerRepresentedPoint_mul`, this supplies
the two group-valued laws needed for the natural represented-point family. -/
theorem rankTwoSection51FreeModuleTensorStabilizerRepresentedPoint_one
    (p : ℕ) (hp : p.Prime)
    (R : Type) [CommRing R] [IsDomain R]
    [Algebra (IntLocalizedAt p hp) R]
    [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
    (A : Type) [CommRing A] [Algebra (IntLocalizedAt p hp) A]
    (f : R →ₐ[IntLocalizedAt p hp] A)
    (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M]
    (e : Module.Basis (Fin 2) R M) :
    rankTwoSection51FreeModuleTensorStabilizerRepresentedPoint
        p hp R A f M e 1 = 1 := by
  rw [← rankTwoSection51FreeModuleTensorStabilizerRepresentedPoint_natural
    p hp R A f M e 1]
  rw [← rankTwoSection51FreeModuleTensorStabilizerRepresentedMulEquiv_apply
    p hp R M e 1]
  rw [map_one]
  exact map_one
    (AffineGroupHopf.Points.mapAlg (representedClosureModel p hp).ambient f)

end StandardModularGoodEmbedding
end VasiuICM
