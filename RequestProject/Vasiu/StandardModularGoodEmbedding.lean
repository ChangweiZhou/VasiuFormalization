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
  change Ideal.comap C.input.toGeneric C.genericImageIdeal.toIdeal = ⊥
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

/-- The alternating form on a free rank-two module transported from its
chosen basis coordinates. -/
def rankTwoAlternatingFormInBasis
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
    simpa [hc] using rankTwoAlternatingForm_basis_similitude R M e g x y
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

/-- The represented rank-two Section 5.1 tensor family is genuinely finite as
a set of mixed tensors. -/
theorem rankTwoSection51TensorFamily_range_finite :
    (Set.range rankTwoSection51TensorFamily).Finite :=
  Set.finite_range _

/-- The represented rank-two certificate that supplies the concrete modular
part of the Va3 §5.1 hypotheses: the exact prime bound, finite degree-two
invariant tensor family, perfect integral symplectic lattice, full generic
similitude identification, universal identity-tensor stabilizer, and the
complete split-`A1` reductive closure at the standard modular indices. -/
structure RankTwoSection51RepresentedCertificate {p : ℕ} {hp : p.Prime}
    {G : Type} [Group G] (ctx : GoodLatticeSourceContext p hp G) : Prop where
  primeAtLeastFive : 5 ≤ p
  genericFibreIsFullSimilitude : Function.Bijective ctx.embedding.f
  latticeIsPerfect : ctx.InducesPerfectFormOnLattice
  section51TensorFamilyIsUniversallyInvariant :
    ∀ (A : Type) [CommRing A] [Algebra (IntLocalizedAt p hp) A]
      (g : (Fin 2 → A) ≃ₗ[A] (Fin 2 → A))
      (i : RankTwoSection51TensorIndex),
      g.toLinearMap.comp
          ((rankTwoSection51BaseChangedTensorFamily p hp A i).comp
            g.symm.toLinearMap) =
        rankTwoSection51BaseChangedTensorFamily p hp A i
  baseChangedIdentityTensorStabilizerIsRepresentedAmbientPoints :
    ∀ (A : Type) [CommRing A] [Algebra (IntLocalizedAt p hp) A],
      baseChangedLinearAutomorphismsEquivRepresentedAmbientPoints p hp A ''
          rankTwoSection51BaseChangedTensorStabilizer p hp A = Set.univ
  representedIdentityTensorStabilizerIsAlgebraMapNatural :
    ∀ (A B : Type) [CommRing A] [CommRing B]
      [Algebra (IntLocalizedAt p hp) A] [Algebra (IntLocalizedAt p hp) B]
      (f : A →ₐ[IntLocalizedAt p hp] B),
      Subgroup.map
          (AffineGroupHopf.Points.mapAlg (representedClosureModel p hp).ambient f)
          (representedIdentityTensorStabilizer p hp A) ≤
        representedIdentityTensorStabilizer p hp B
  freeModuleIdentityTensorStabilizerIsFull :
    ∀ (R : Type) [CommRing R] [IsDomain R]
      [Algebra (IntLocalizedAt p hp) R]
      [Module.FaithfullyFlat (IntLocalizedAt p hp) R]
      (M : Type) [AddCommGroup M] [Module R M] [Module.Free R M],
      rankTwoSection51FreeModuleTensorStabilizer R M = Set.univ
  localizedIdentityTensorStabilizerIsFull :
    rankTwoSection51LocalizedTensorStabilizer p hp = Set.univ
  localizedIdentityTensorStabilizerIsIntegralSimilitudePoints :
    localizedLinearAutomorphismsEquivIntegralSimilitudePoints p hp ''
        rankTwoSection51LocalizedTensorStabilizer p hp = Set.univ
  identityTensorStabilizerHasUniversalReductiveClosure :
    (∀ (A : Type) [CommRing A] [Algebra (IntLocalizedAt p hp) A],
      (↑(representedIdentityTensorStabilizer p hp A) :
          Set ((representedClosureModel p hp).ambient.Points A)) = Set.univ) ∧
      (representedClosureModel p hp).HasReductiveGL2GeometricFibres
  standardLatticeEnvelopsIdentityTensorFamily :
    RankTwoSection51StandardLatticeEnvelopsIdentityTensorFamily p hp
  section51TensorFamilyIsFinite :
    (Set.range rankTwoSection51TensorFamily).Finite
  section51TensorDegreeIsAtMostTwo :
    ∀ i, rankTwoSection51TensorDegree i ≤ 2
  section51TensorFamilyIsInvariant :
    ∀ (g : RankTwoSection51Space ≃ₗ[ℚ] RankTwoSection51Space)
      (i : RankTwoSection51TensorIndex),
      g.toLinearMap.comp
          ((rankTwoSection51TensorFamily i).comp g.symm.toLinearMap) =
        rankTwoSection51TensorFamily i
  representedClosureIsWholeAmbient :
    ∃ C : GoodLatticeSourceContext.RepresentedClosureModel.{0} ctx,
      C.genericImageIdeal = ⊥ ∧
      C.input.contractedIdeal = ⊥ ∧
      C.closureData.toContractedClosureData.toClosedSubgroup =
        AffineGroupHopf.ClosedSubgroup.whole C.ambient
  closureIsReductive : ctx.HasReductiveGL2RepresentedClosure
  closureHasCompleteSplitA1Presentation : ctx.HasCompleteSplitA1RepresentedClosure

/-- The narrow rank-two Corollary 5.8.6 certificate used at the modular
indices.  It records the derived identification with the full rank-two
similitude group together with the actual good lattice and its represented
reductive closure, rather than relabelling rational-point bijectivity alone as
the §5.8.1 condition. -/
noncomputable def rankTwoBoundary : GoodEmbeddingBoundary.{0} where
  IsReductiveZariskiClosureWithRespectTo := fun ctx =>
    GoodLatticeSourceContext.HasReductiveGL2RepresentedClosure ctx
  IsGoodEmbeddingWithRespectTo := fun embedding =>
    ∃ ctx : GoodLatticeSourceContext _ _ _,
      ctx.embedding = embedding ∧ RankTwoSection51RepresentedCertificate ctx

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
closed field base change.  This is the base-change-universal reductive-closure
statement required by the rank-two instance of Va3's very-well-positioned
condition. -/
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

/-- The actual modular embedding is the full rank-two similitude embedding. -/
theorem embedding_isGoodWithRespectTo
    (p : ℕ) (hp : p.Prime) (five_le_p : 5 ≤ p) :
  rankTwoBoundary.IsGoodEmbeddingWithRespectTo
      (ModularCurveGoodLattice.context p hp).embedding := by
  refine ⟨ModularCurveGoodLattice.context p hp, rfl, ?_⟩
  exact
    { primeAtLeastFive := five_le_p
      genericFibreIsFullSimilitude :=
        StandardModularZariskiClosure.context_embedding_bijective p hp
      latticeIsPerfect := ModularCurveGoodLattice.lattice_inducesPerfectForm p hp
      section51TensorFamilyIsUniversallyInvariant :=
        rankTwoSection51BaseChangedTensorFamily_conjugation_invariant p hp
      baseChangedIdentityTensorStabilizerIsRepresentedAmbientPoints :=
        baseChangedIdentityTensorStabilizer_image_eq_representedAmbientPoints p hp
      representedIdentityTensorStabilizerIsAlgebraMapNatural :=
        representedIdentityTensorStabilizer_natural p hp
      freeModuleIdentityTensorStabilizerIsFull :=
        rankTwoSection51FreeModuleTensorStabilizer_eq_fullLinearGroup p hp
      localizedIdentityTensorStabilizerIsFull :=
        rankTwoSection51LocalizedTensorStabilizer_eq_fullLinearGroup p hp
      localizedIdentityTensorStabilizerIsIntegralSimilitudePoints :=
        localizedIdentityTensorStabilizer_image_eq_integralSimilitudePoints p hp
      identityTensorStabilizerHasUniversalReductiveClosure :=
        rankTwoSection51IdentityTensorStabilizer_hasUniversalReductiveClosure p hp
      standardLatticeEnvelopsIdentityTensorFamily :=
        rankTwoSection51StandardLattice_envelopsIdentityTensorFamily p hp
      section51TensorFamilyIsFinite :=
        rankTwoSection51TensorFamily_range_finite
      section51TensorDegreeIsAtMostTwo :=
        rankTwoSection51TensorDegree_le_two
      section51TensorFamilyIsInvariant :=
        rankTwoSection51TensorFamily_conjugation_invariant
      representedClosureIsWholeAmbient := by
        let C := representedClosureModel p hp
        have hGeneric : Function.Injective C.input.toGeneric := by
          rw [representedClosureModel_input_eq]
          exact StandardModularZariskiClosure.toGeneric_injective p hp
        exact ⟨C,
          GoodLatticeSourceContext.RepresentedClosureModel.genericImageIdeal_eq_bot C,
          GoodLatticeSourceContext.RepresentedClosureModel.contractedIdeal_eq_bot C hGeneric,
          GoodLatticeSourceContext.RepresentedClosureModel.closureClosedSubgroup_eq_whole C
            hGeneric⟩
      closureIsReductive := exactClosure_isReductiveWithRespectTo p hp
      closureHasCompleteSplitA1Presentation :=
        hasCompleteSplitA1RepresentedClosure p hp }

end StandardModularGoodEmbedding
end VasiuICM
